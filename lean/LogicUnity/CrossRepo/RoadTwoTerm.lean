import LogicUnity.CrossRepo.ConeBuchholzLevels
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex

/-!
# Buchholz's terms as two-row matrices

A column is a pair (depth, label), with the lexicographic order. Fix `n`. A term whose subscripts are at most `n` is written in
preorder, and `D_v b` becomes the path with the labels `v, v+1, …, n`, followed by `b` (`encP`, `encT`). In this way the label
grows by at most one along a branch, and no other change of the term is needed.

* `cmpP`, `cmpT`: the map keeps the order.
* `OK`: a condition on lists. If `c'` comes after `c`, and is its next sibling, or a descendant with the same label such that all
  labels between them on the branch are larger, then the list from `c'` on is not above the list from `c` on, shifted.
* **`ok_encT`**: the lists of ordinal terms satisfy `OK`.
-/

namespace LogicUnity.CrossRepo.RoadTwo

open DotBuchholzReferenceSource

/-- (depth, label), lexicographic. -/
abbrev Col := ℕ ×ₗ ℕ
abbrev co (d w : ℕ) : Col := toLex (d, w)
/-- depth -/
abbrev dp (c : Col) : ℕ := (ofLex c).1
/-- label -/
abbrev lb (c : Col) : ℕ := (ofLex c).2

theorem co_lt {a b c d : ℕ} : co a b < co c d ↔ a < c ∨ a = c ∧ b < d := Prod.Lex.toLex_lt_toLex
theorem col_lt {c c' : Col} : c < c' ↔ dp c < dp c' ∨ dp c = dp c' ∧ lb c < lb c' := Prod.Lex.lt_iff

def sh (s : ℕ) (l : List Col) : List Col := l.map fun c => co (dp c + s) (lb c)
@[simp] theorem sh_nil (s : ℕ) : sh s [] = [] := rfl
@[simp] theorem sh_cons (s : ℕ) (c : Col) (l : List Col) : sh s (c :: l) = co (dp c + s) (lb c) :: sh s l := rfl
@[simp] theorem sh_append (s : ℕ) (l l' : List Col) : sh s (l ++ l') = sh s l ++ sh s l' := by simp [sh]
@[simp] theorem sh_zero (l : List Col) : sh 0 l = l := (List.map_congr_left fun _ _ => rfl).trans (List.map_id l)

theorem app_lt (P : List Col) {Q R : List Col} (h : Q < R) : P ++ Q < P ++ R := by
  induction P with
  | nil => exact h
  | cons a P ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih⟩)
theorem app_le (P : List Col) {Q R : List Col} (h : Q ≤ R) : P ++ Q ≤ P ++ R := by
  rcases h.lt_or_eq with h | rfl
  · exact (app_lt P h).le
  · exact le_rfl

/-- The first column, if there is one, has depth at most `d`. -/
def Hd (X : List Col) (d : ℕ) : Prop := ∀ c T, X = c :: T → dp c ≤ d
theorem Hd.nil (d : ℕ) : Hd [] d := fun _ _ h => by cases h
theorem Hd.mono {X : List Col} {d e : ℕ} (h : Hd X d) (l : d ≤ e) : Hd X e := fun c T q => (h c T q).trans l
theorem Hd.app {X Y : List Col} {d : ℕ} (h : Hd X d) (h' : Hd Y d) : Hd (X ++ Y) d := by
  cases X with
  | nil => exact h'
  | cons a X => intro c T q; cases q; exact h a X rfl

/-! ### Paths -/

/-- `k + 1` columns, depth and label growing by one. -/
def pl : ℕ → ℕ → ℕ → List Col
  | 0, d, w => [co d w]
  | k + 1, d, w => co d w :: pl k (d + 1) (w + 1)

/-- The path without its first column. -/
def tl : ℕ → ℕ → ℕ → List Col
  | 0, _, _ => []
  | k + 1, d, w => pl k (d + 1) (w + 1)

theorem pl_eq (k d w : ℕ) : pl k d w = co d w :: tl k d w := by cases k <;> rfl

theorem mem_pl {k d w : ℕ} {c : Col} (h : c ∈ pl k d w) : d ≤ dp c ∧ w ≤ lb c := by
  induction k generalizing d w with
  | zero => simp only [pl, List.mem_singleton] at h; subst h; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨le_rfl, le_rfl⟩
    · have := ih h; omega
theorem mem_tl {k d w : ℕ} {c : Col} (h : c ∈ tl k d w) : d < dp c ∧ w < lb c := by
  cases k with
  | zero => cases h
  | succ k => exact mem_pl h

theorem sh_pl (s k d w : ℕ) : sh s (pl k d w) = pl k (d + s) w := by
  induction k generalizing d w with
  | zero => rfl
  | succ k ih => rw [pl, sh_cons, ih, show d + 1 + s = d + s + 1 by omega]; rfl

theorem split {A₁ A₂ B S : List Col} {c : Col} (h : A₁ ++ A₂ = B ++ c :: S) :
    (∃ A, A₁ = B ++ c :: A ∧ S = A ++ A₂) ∨ ∃ B', B = A₁ ++ B' ∧ A₂ = B' ++ c :: S := by
  induction A₁ generalizing B with
  | nil => exact .inr ⟨B, rfl, h⟩
  | cons a A₁ ih =>
    cases B with
    | nil => cases h; exact .inl ⟨A₁, rfl, rfl⟩
    | cons b B =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      rcases ih h' with ⟨A, rfl, rfl⟩ | ⟨B', rfl, rfl⟩
      · exact .inl ⟨A, rfl, rfl⟩
      · exact .inr ⟨B', rfl, rfl⟩

/-! ### Terms -/

def ix : OrdIdx → ℕ
  | .fin m => m
  | .omega => 0

variable (n : ℕ)

mutual
def encP (d : ℕ) : PTerm → List Col
  | .D v b => pl (n - ix v) d (ix v) ++ encT (d + (n - ix v) + 1) b
def encT (d : ℕ) : Term → List Col
  | [] => []
  | x :: xs => encP d x ++ encT d xs
end

theorem ix_lt {u v : OrdIdx} (hu : u < .fin (n + 1)) (hv : v < .fin (n + 1)) (h : u < v) : ix u < ix v := by
  cases u <;> cases v <;> simp_all [ix]
theorem ix_le {u : OrdIdx} (hu : u < .fin (n + 1)) : ix u ≤ n := by
  cases u with
  | fin m => have := (OrdIdx.fin_lt_fin _ _).1 hu; show m ≤ n; omega
  | omega => exact Nat.zero_le n
theorem ix_fin {u : OrdIdx} (hu : u < .fin (n + 1)) : u = .fin (ix u) := by
  cases u <;> simp_all [ix]

theorem sh_enc : (∀ p : PTerm, ∀ s d, sh s (encP n d p) = encP n (d + s) p) ∧ ∀ a : Term, ∀ s d, sh s (encT n d a) = encT n (d + s) a := by
  have key : ∀ m, (∀ p : PTerm, p.wt ≤ m → ∀ s d, sh s (encP n d p) = encP n (d + s) p) ∧
      ∀ a : Term, Term.wt a ≤ m → ∀ s d, sh s (encT n d a) = encT n (d + s) a := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun p h => by cases p; simp [PTerm.wt] at h, fun a h s d => ?_⟩
      cases a with
      | nil => simp [encT]
      | cons x xs => simp [Term.wt] at h
    | succ m ih =>
      refine ⟨fun p h s d => ?_, fun a h s d => ?_⟩
      · cases p with | D v b =>
        simp only [PTerm.wt] at h
        rw [encP, sh_append, sh_pl, ih.2 b (by omega), encP]
        congr 2; omega
      · cases a with
        | nil => simp [encT]
        | cons x xs =>
          simp only [Term.wt] at h
          rw [encT, sh_append, ih.1 x (by omega), ih.2 xs (by omega), encT]
  exact ⟨fun p => (key _).1 p le_rfl, fun a => (key _).2 a le_rfl⟩

theorem hd_encT (d : ℕ) (a : Term) : Hd (encT n d a) d := by
  cases a with
  | nil => rw [encT]; exact .nil d
  | cons x xs =>
    cases x with | D v b =>
    intro c T h
    rw [encT, encP, pl_eq] at h
    simp only [List.cons_append, List.cons.injEq] at h
    rw [← h.1]; exact le_rfl

theorem dp_enc : (∀ p : PTerm, ∀ d, ∀ c ∈ encP n d p, d ≤ dp c) ∧ ∀ a : Term, ∀ d, ∀ c ∈ encT n d a, d ≤ dp c := by
  have key : ∀ m, (∀ p : PTerm, p.wt ≤ m → ∀ d, ∀ c ∈ encP n d p, d ≤ dp c) ∧
      ∀ a : Term, Term.wt a ≤ m → ∀ d, ∀ c ∈ encT n d a, d ≤ dp c := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun p h => by cases p; simp [PTerm.wt] at h, fun a h d c hc => ?_⟩
      cases a with
      | nil => simp [encT] at hc
      | cons x xs => simp [Term.wt] at h
    | succ m ih =>
      refine ⟨fun p h d c hc => ?_, fun a h d c hc => ?_⟩
      · cases p with | D v b =>
        simp only [PTerm.wt] at h
        rw [encP] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact (mem_pl hc).1
        · have := ih.2 b (by omega) _ c hc; omega
      · cases a with
        | nil => simp [encT] at hc
        | cons x xs =>
          simp only [Term.wt] at h
          rw [encT] at hc
          rcases List.mem_append.1 hc with hc | hc
          · exact ih.1 x (by omega) _ c hc
          · exact ih.2 xs (by omega) _ c hc
  exact ⟨fun p => (key _).1 p le_rfl, fun a => (key _).2 a le_rfl⟩

/-- **The map keeps the order**, also when the smaller list goes on at a lower depth. -/
theorem cmp : (∀ a b : PTerm, a.SubscriptsLt (.fin (n + 1)) → b.SubscriptsLt (.fin (n + 1)) → PLT a b → ∀ d X Y, Hd X d →
      encP n d a ++ X < encP n d b ++ Y) ∧
    ∀ a b : Term, Term.SubscriptsLt (.fin (n + 1)) a → Term.SubscriptsLt (.fin (n + 1)) b → TLT a b → ∀ d X Y, (∀ c T, X = c :: T → dp c < d) →
      encT n d a ++ X < encT n d b ++ Y := by
  have key : ∀ m, (∀ a b : PTerm, a.wt ≤ m → a.SubscriptsLt (.fin (n + 1)) → b.SubscriptsLt (.fin (n + 1)) → PLT a b → ∀ d X Y, Hd X d →
      encP n d a ++ X < encP n d b ++ Y) ∧
    ∀ a b : Term, Term.wt a ≤ m → Term.SubscriptsLt (.fin (n + 1)) a → Term.SubscriptsLt (.fin (n + 1)) b → TLT a b →
      ∀ d X Y, (∀ c T, X = c :: T → dp c < d) → encT n d a ++ X < encT n d b ++ Y := by
    have nil : ∀ b : Term, TLT [] b → ∀ d X Y, (∀ c T, X = c :: T → dp c < d) → encT n d [] ++ X < encT n d b ++ Y := by
      intro b lt d X Y hX
      cases b with
      | nil => exact (not_TLT_nil _ lt).elim
      | cons y ys =>
        cases y with | D v c =>
        rw [encT, encT, encP, pl_eq]
        cases X with
        | nil => exact List.nil_lt_cons _ _
        | cons x X => exact List.cons_lt_cons_iff.2 (.inl (col_lt.2 (.inl (hX x X rfl))))
    intro m
    induction m with
    | zero =>
      refine ⟨fun p _ h => by cases p; simp [PTerm.wt] at h, fun a b h _ _ lt => ?_⟩
      cases a with
      | nil => exact nil b lt
      | cons x xs => simp [Term.wt] at h
    | succ m ih =>
      refine ⟨fun p q h hp hq lt d X Y hX => ?_, fun a b h ha hb lt => ?_⟩
      · cases p with | D u a =>
        cases q with | D v b =>
        simp only [PTerm.wt] at h
        rcases (PLT_iff _ _ _ _).1 lt with l | ⟨rfl, l⟩
        · rw [encP, encP, pl_eq, pl_eq]
          exact List.cons_lt_cons_iff.2 (.inl (co_lt.2 (.inr ⟨rfl, ix_lt n hp.1 hq.1 l⟩)))
        · rw [encP, encP, List.append_assoc, List.append_assoc]
          exact app_lt _ (ih.2 a b (by omega) hp.2 hq.2 l _ X Y fun c T e => by have := hX c T e; omega)
      · cases a with
        | nil => exact nil b lt
        | cons x xs =>
          cases b with
          | nil => exact (not_TLT_nil _ lt).elim
          | cons y ys =>
            simp only [Term.wt] at h
            intro d X Y hX
            rw [encT, encT, List.append_assoc, List.append_assoc]
            rcases (TLT_cons_cons _ _ _ _).1 lt with l | ⟨rfl, l⟩
            · exact ih.1 x y (by omega) ha.1 hb.1 l d _ _ ((hd_encT n d xs).app fun c T e => (hX c T e).le)
            · exact app_lt _ (ih.2 xs ys (by omega) ha.2 hb.2 l d X Y hX)
  exact ⟨fun a b => (key _).1 a b le_rfl, fun a b => (key _).2 a b le_rfl⟩

/-- Decreasing sums: leaving out the first summand gives nothing larger. -/
theorem sib_le {x : PTerm} {xs : Term} (h : IsOT (x :: xs)) (hs : Term.SubscriptsLt (.fin (n + 1)) (x :: xs)) {d : ℕ} {X : List Col}
    (hX : ∀ c T, X = c :: T → dp c < d) : encT n d xs ++ X ≤ encP n d x ++ (encT n d xs ++ X) := by
  induction xs generalizing x with
  | nil =>
    cases x with | D v b =>
    rw [encT, encP, pl_eq]
    cases X with
    | nil => exact (List.nil_lt_cons _ _).le
    | cons c X => exact (List.cons_lt_cons_iff.2 (.inl (col_lt.2 (.inl (hX c X rfl))))).le
  | cons y ys ih =>
    rcases h.2.2 y List.mem_cons_self with l | rfl
    · conv_lhs => rw [encT, List.append_assoc]
      exact ((cmp n).1 y x hs.2.1 hs.1 l d _ _ ((hd_encT n d ys).app fun c T e => (hX c T e).le)).le
    · conv_lhs => rw [encT, List.append_assoc]
      conv_rhs => rw [encT, List.append_assoc]
      exact app_le _ (ih h.2.1 hs.2)

/-! ### The condition -/

/-- The columns of `B` between `c` and `c'`: all deeper than `c`; and `c'` is the next sibling of `c`, or a descendant with the same
label such that the labels between them on the branch are larger. -/
def Rel (c : Col) (B : List Col) (c' : Col) : Prop := (∀ q ∈ B, dp c < dp q) ∧
  (dp c' = dp c ∨ dp c < dp c' ∧ lb c' = lb c ∧ ∀ B₁ q B₂, B = B₁ ++ q :: B₂ → dp q < dp c' → (∀ z ∈ B₂, dp q < dp z) → lb c < lb q)

def Here (c : Col) (T : List Col) : Prop := ∀ B c' S, T = B ++ c' :: S → Rel c B c' → c' :: S ≤ sh (dp c' - dp c) (c :: T)

def OK : List Col → Prop
  | [] => True
  | c :: T => Here c T ∧ OK T

theorem OK.at {G T : List Col} {c : Col} (h : OK (G ++ c :: T)) : Here c T := by
  induction G with
  | nil => exact h.1
  | cons a G ih => exact ih h.2

theorem encP_fin (d u : ℕ) (b : Term) : encP n d (.D (.fin u) b) = pl (n - u) d u ++ encT n (d + (n - u) + 1) b := by rw [encP]; rfl

/-- A column of a term with label `w` whose ancestors have larger labels starts a subterm `D_w e` with `e ∈ G_w`. -/
theorem find {w : ℕ} (hw : w ≤ n) (m : ℕ) : ∀ b : Term, Term.wt b ≤ m → Term.SubscriptsLt (.fin (n + 1)) b → ∀ d B c S, encT n d b = B ++ c :: S → lb c = w →
    (∀ B₁ q B₂, B = B₁ ++ q :: B₂ → dp q < dp c → (∀ z ∈ B₂, dp q < dp z) → w < lb q) →
    ∃ e X, e ∈ Term.G (.fin w) b ∧ Term.SubscriptsLt (.fin (n + 1)) e ∧ d ≤ dp c ∧ Hd X (dp c) ∧
      c :: S = pl (n - w) (dp c) w ++ encT n (dp c + (n - w) + 1) e ++ X := by
  induction m with
  | zero =>
    intro b h _ d B c S e
    cases b with
    | nil => rw [encT] at e; simp at e
    | cons x xs => simp [Term.wt] at h
  | succ m ih =>
    intro b h hb d B c S e lc anc
    cases b with
    | nil => rw [encT] at e; simp at e
    | cons x xs =>
    cases x with | D v b =>
    simp only [Term.wt, PTerm.wt] at h
    obtain ⟨u, rfl⟩ : ∃ u, v = OrdIdx.fin u := ⟨_, ix_fin n hb.1.1⟩
    have hv : u ≤ n := ix_le n hb.1.1
    rw [encT] at e
    rcases split e with ⟨A, e1, rfl⟩ | ⟨B', rfl, e1⟩
    swap
    · obtain ⟨f, X, h1, h2, h3, h4, h5⟩ := ih xs (by omega) hb.2 d B' c S e1 lc fun B₁ q B₂ q1 => anc (encP n d (.D (.fin u) b) ++ B₁) q B₂ (by rw [q1, List.append_assoc])
      exact ⟨f, X, by rw [Term.G]; exact List.mem_append_right _ h1, h2, h3, h4, h5⟩
    clear e
    rw [encP_fin] at e1
    rcases split e1 with ⟨A', e', rfl⟩ | ⟨B', rfl, e'⟩
    · -- on the path
      rw [pl_eq] at e'
      cases B with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e'
        have : u = w := lc
        subst this
        refine ⟨b, encT n d xs, ?_, hb.1.2, le_rfl, hd_encT n d xs, ?_⟩
        · rw [Term.G, PTerm.G, if_neg (OrdIdx.lt_irrefl _)]; simp
        · show _ = pl (n - u) d u ++ encT n (d + (n - u) + 1) b ++ _
          rw [pl_eq]; simp [List.append_assoc]
      | cons q B₂ =>
        obtain ⟨rfl, e2⟩ := List.cons.inj e'
        have e2 : tl (n - u) d u = B₂ ++ c :: A' := e2
        have hc := mem_tl (k := n - u) (d := d) (w := u) (c := c) (by rw [e2]; simp)
        have := anc [] _ B₂ rfl hc.1 fun z hz => (mem_tl (k := n - u) (d := d) (w := u) (c := z) (by rw [e2]; exact List.mem_append_left _ hz)).1
        have t1 : lb (co d (u)) = u := rfl
        omega
    · obtain ⟨f, X, h1, h2, h3, h4, h5⟩ := ih b (by omega) hb.1.2 _ B' c A e' lc fun B₁ q B₂ q1 =>
        anc (pl (n - u) d (u) ++ B₁) q B₂ (by rw [q1, List.append_assoc])
      have wv : w < u := by
        refine anc [] (co d (u)) (tl (n - u) d (u) ++ B') (by rw [pl_eq]; rfl) (show d < dp c by omega) fun z hz => ?_
        rcases List.mem_append.1 hz with hz | hz
        · exact (mem_tl hz).1
        · have := (dp_enc n).2 b _ z (e' ▸ List.mem_append_left _ hz)
          show d < dp z; omega
      refine ⟨f, X ++ encT n d xs, ?_, h2, by omega, h4.app ((hd_encT n d xs).mono (by omega)), ?_⟩
      · rw [Term.G, PTerm.G, if_neg fun l => ?_]
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
        · have := (OrdIdx.fin_lt_fin _ _).1 l; omega
      · rw [← List.append_assoc, ← h5]; rfl

/-- One term `D_v b`, followed by `X`. -/
theorem ok_path {v : ℕ} {b : Term} (hb : Term.SubscriptsLt (.fin (n + 1)) b) (G : ∀ e ∈ Term.G (.fin v) b, TLT e b) {d₀ : ℕ} {X : List Col} (hX : Hd X d₀)
    (k : ℕ) : ∀ d w, w + k = n → v ≤ w → d₀ ≤ d → OK (encT n (d + k + 1) b ++ X) → (d = d₀ → X ≤ pl k d w ++ (encT n (d + k + 1) b ++ X)) →
      OK (pl k d w ++ (encT n (d + k + 1) b ++ X)) := by
  have here : ∀ k d w, w + k = n → v ≤ w → d₀ ≤ d → (d = d₀ → X ≤ pl k d w ++ (encT n (d + k + 1) b ++ X)) →
      Here (co d w) (tl k d w ++ (encT n (d + k + 1) b ++ X)) := by
    intro k d w wk vw dd sib B c S e R
    have wn : w ≤ n := by omega
    rcases split e with ⟨A, e1, rfl⟩ | ⟨B₁, rfl, e1⟩
    · have := mem_tl (k := k) (d := d) (w := w) (c := c) (e1 ▸ by simp)
      rcases R.2 with h | ⟨-, h, -⟩
      · have : dp c = d := h; omega
      · have : lb c = w := h; omega
    clear e
    rcases split e1 with ⟨A, e, rfl⟩ | ⟨B₂, rfl, e⟩
    · have dc := (dp_enc n).2 b _ c (by rw [e]; simp)
      rcases R.2 with h | ⟨h1, h2, h3⟩
      · have : dp c = d := h; omega
      obtain ⟨f, Z, g1, g2, -, g4, g5⟩ := find n wn (Term.wt b) b le_rfl hb _ B₁ c A e h2 fun C₁ q C₂ q1 =>
        h3 (tl k d w ++ C₁) q C₂ (by rw [q1, List.append_assoc])
      have lt : TLT f b := G f (Term.G_mono (by
        rcases vw.lt_or_eq with l | rfl
        · exact .inl ((OrdIdx.fin_lt_fin _ _).2 l)
        · exact .inr rfl) g1)
      have hd : d + (dp c - d) = dp c := by have : d < dp c := h1; omega
      have kn : n - w = k := by omega
      rw [← List.cons_append, g5, ← List.cons_append, ← pl_eq, sh_append, sh_append, sh_pl, (sh_enc n).2]
      show _ ≤ pl k (d + (dp c - d)) w ++ (encT n (d + k + 1 + (dp c - d)) b ++ _)
      rw [hd, show d + k + 1 + (dp c - d) = dp c + k + 1 by omega, kn, List.append_assoc, List.append_assoc]
      refine (app_lt _ ((cmp n).2 f b g2 hb lt _ _ _ fun z T hz => ?_)).le
      have := (g4.app (hX.mono (show d₀ ≤ dp c by omega))) z T hz
      omega
    · cases B₂ with
      | nil =>
        have c0 := hX c S e
        have : dp c = d := by
          rcases R.2 with h | ⟨h1, -, -⟩
          · exact h
          · have : d < dp c := h1; omega
        have s := sib (by omega)
        rw [show dp c - dp (co d w) = 0 by show dp c - d = 0; omega, sh_zero, ← List.cons_append, ← pl_eq]
        simpa using e ▸ s
      | cons q B₂ =>
        have h1 := hX q _ e
        have h2 : d < dp q := R.1 q (by simp)
        omega
  induction k with
  | zero =>
    intro d w wk vw dd ok sib
    exact ⟨here 0 d w wk vw dd sib, ok⟩
  | succ k ih =>
    intro d w wk vw dd ok sib
    refine ⟨here (k + 1) d w wk vw dd sib, ?_⟩
    have := ih (d + 1) (w + 1) (by omega) (by omega) (by omega)
    rw [show d + 1 + k + 1 = d + (k + 1) + 1 by omega] at this
    exact this ok fun h => by omega

/-- **The lists of ordinal terms satisfy `OK`.** -/
theorem ok_encT (m : ℕ) : ∀ a : Term, Term.wt a ≤ m → IsOT a → Term.SubscriptsLt (.fin (n + 1)) a → ∀ d X, OK X → (∀ c T, X = c :: T → dp c < d) →
    OK (encT n d a ++ X) := by
  induction m with
  | zero =>
    intro a h _ _ d X hX _
    cases a with
    | nil => rw [encT]; exact hX
    | cons x xs => simp [Term.wt] at h
  | succ m ih =>
    intro a h ha hs d X hX hd
    cases a with
    | nil => rw [encT]; exact hX
    | cons x xs =>
    have sib := sib_le n ha hs hd
    cases x with | D v b =>
    simp only [Term.wt, PTerm.wt] at h
    have h1 := ih xs (by omega) ha.2.1 hs.2 d X hX hd
    have h2 : Hd (encT n d xs ++ X) d := (hd_encT n d xs).app fun c T e => (hd c T e).le
    have hv := ix_le n hs.1.1
    have ev := ix_fin n hs.1.1
    have h3 := ih b (by omega) ha.1.1 hs.1.2 (d + (n - ix v) + 1) _ h1 fun c T e => by have := h2 c T e; omega
    rw [encT, encP, List.append_assoc, List.append_assoc]
    rw [encP, List.append_assoc] at sib
    exact ok_path n (v := ix v) hs.1.2 (fun e he => ha.1.2 e (by rw [ev]; exact he)) h2 _ d (ix v) (by omega) le_rfl le_rfl h3 fun _ => sib

#print axioms cmp
#print axioms ok_encT

end LogicUnity.CrossRepo.RoadTwo
