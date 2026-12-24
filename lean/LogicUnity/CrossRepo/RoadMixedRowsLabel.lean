import LogicUnity.CrossRepo.RoadMixedRowsRun

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 7: the labels of the described rows are the ones that the reader finds

`Ok G a`: at the place a of the table G the label fits to the shape of the named row, and the first entry is no reason to take a piece for a block. **`ok_ct`**: all rows of a content are of this kind.
**`run_eq`**: if the rows of a tape have the shapes, names and first entries of the described rows, then `run` is `runL`.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open Frt

def shl : Lab → Shp | .n | .nc | .nb => .n | .a | .k | .g => .a | .b => .b | .c => .c
/-- The table G has the rows L from the place n. -/
def Ld (G : ℕ → Tr) : ℕ → List Tr → Prop | _, [] => True | n, r :: L => G n = r ∧ Ld G (n+1) L
def sg (G : ℕ → Tr) (x : ℕ) : Shp := if x < 4 then .n else shl (G x).1
/-- f may be a first entry: it is the outer place 3, or the place of a row that is not the first row of a piece without block. -/
def Bd (G : ℕ → Tr) (f : ℕ) : Prop := f = 3 ∨ 4 ≤ f ∧ ((G f).1 ≠ .a ∨ shl (G (f+1)).1 ≠ .n)
def Fit (G : ℕ → Tr) (l : Lab) (x : ℕ) : Prop :=
  match l with | .nc => sg G x = .c | .nb | .g => sg G x = .b | .a | .k => sg G x = .n | .n => sg G x = .n ∨ sg G x = .a | _ => True
def Fe (G : ℕ → Tr) (l : Lab) (f : ℕ) : Prop := if shl l = .n then f = 0 else Bd G f
structure Ok (G : ℕ → Tr) (a : ℕ) : Prop where
  lt : (G a).2.1 < a
  fit : Fit G (G a).1 (G a).2.1
  fe : Fe G (G a).1 (G a).2.2
  kid : (G a).1 = .k → shl (G (a+1)).1 = .n ∧ ∃ p, a < p ∧ (G p).2.2 = a
def Oks (G : ℕ → Tr) (n m : ℕ) : Prop := ∀ a, n ≤ a → a < n + m → Ok G a

variable {G : ℕ → Tr}
theorem ld_app : ∀ {L L' : List Tr} {n : ℕ}, Ld G n (L ++ L') ↔ Ld G n L ∧ Ld G (n + L.length) L'
  | [], _, _ => by simp [Ld]
  | r :: L, L', n => by simp only [List.cons_append, Ld, ld_app (L := L), List.length_cons, and_assoc, show n + 1 + L.length = n + (L.length + 1) by omega]
theorem Oks.app {n m k : ℕ} (h : Oks G n m) (h' : Oks G (n+m) k) : Oks G n (m+k) := fun a l l' => by
  rcases lt_or_ge a (n+m) with c | c
  · exact h a l c
  · exact h' a c (by omega)
theorem Oks.one {n : ℕ} (h : Ok G n) : Oks G n 1 := by
  intro a l l'
  obtain rfl : a = n := by omega
  exact h
theorem ok_mk {a : ℕ} {l : Lab} {x f : ℕ} (e : G a = (l, x, f)) (h : x < a) (h' : Fit G l x) (h'' : Fe G l f) (k : l ≠ .k) : Ok G a :=
  ⟨by rw [e]; exact h, by rw [e]; exact h', by rw [e]; exact h'', by rw [e]; exact fun c => (k c).elim⟩
theorem sg_of {a : ℕ} {r : Tr} (h : 4 ≤ a) (e : G a = r) : sg G a = shl r.1 := by rw [sg, if_neg (by omega), e]
theorem bd_of {a : ℕ} {r : Tr} (h : 4 ≤ a) (e : G a = r) (k : r.1 ≠ .a) : Bd G a := .inr ⟨h, .inl (by rw [e]; exact k)⟩

theorem ok_lr : ∀ (F : Frt) (p n : ℕ), Pure F → p < n → 4 ≤ n → (sg G p = .n ∨ sg G p = .a) → Ld G n (lr p n F) → Oks G n (fsz F)
  | .nil, _, _, _, _, _, _, _ => fun a l l' => by simp [fsz] at l'; omega
  | .cons l k r, p, n, h, hp, hn, hs, L => by
    simp only [lr, List.cons_append, Ld, ld_app, lr_len] at L
    obtain ⟨e, L₁, L₂⟩ := L
    exact ((Oks.one (ok_mk e hp hs (by simp [Fe, shl]) (by simp))).app (ok_lr k n (n+1) h.2.1 (by omega) (by omega) (.inl (sg_of hn e)) L₁)).app
      (ok_lr r p _ h.2.2 (by omega) (by omega) hs (by rw [← Nat.add_assoc]; exact L₂))
section
variable {m c : ℕ} (hc : Bd G c) (sm : sg G m = .a)
include hc sm
theorem ok_pd : ∀ j, Ld G (m+1) (pd m c j) → Oks G (m+1) (5+6*j) := by
  have R : ∀ {l : Lab} {f a : ℕ}, m < a → (l = .n ∧ f = 0 ∨ l = .b ∧ f = c ∨ l = .c ∧ f = c) → G a = (l, m, f) → Oks G a 1 := by
    intro l f a h k e
    refine .one (ok_mk e h ?_ ?_ ?_) <;> rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fit, Fe, shl, sm, hc]
  intro j
  induction j with
  | zero =>
    intro h
    simp only [pd, Ld] at h
    obtain ⟨a, b, c, d, e, _⟩ := h
    exact ((((R (by omega) (by simp) a).app (R (by omega) (by simp) b)).app (R (by omega) (by simp) c)).app (R (by omega) (by simp) d)).app (R (by omega) (by simp) e)
  | succ j ih =>
    intro h
    simp only [pd, ld_app, pd_len, Ld] at h
    obtain ⟨h, a, b, c, d, e, f, _⟩ := h
    exact ((((((ih h).app (R (by omega) (by simp) a)).app (R (by omega) (by simp) b)).app (R (by omega) (by simp) c)).app (R (by omega) (by simp) d)).app (R (by omega) (by simp) e)).app (R (by omega) (by simp) f)
end
theorem pd_get {m c : ℕ} : ∀ {j : ℕ}, Ld G (m+1) (pd m c j) → G (m+4+6*j) = (.c, m, c) ∧ G (m+2+6*j) = (.b, m, c)
  | 0, h => by simp only [pd, Ld] at h; exact ⟨h.2.2.2.1, h.2.1⟩
  | j+1, h => by
    simp only [pd, ld_app, pd_len, Ld] at h
    obtain ⟨_, a, b, c, d, e, _⟩ := h
    exact ⟨by rw [← e]; congr 1; omega, by rw [← c]; congr 1; omega⟩
theorem pd_one {m c n : ℕ} : ∀ {j : ℕ} {L : List Tr}, Ld G n (pd m c j ++ L) → G n = (.n, m, 0)
  | 0, _, h => h.1
  | j+1, L, h => by rw [pd, List.append_assoc] at h; exact pd_one h

/-- What is to be shown for the content of e. -/
def Rk (G : ℕ → Tr) (e : Expr) : Prop := ∀ c n, 4 ≤ n → c < n → Bd G c → sg G n = .n → Ld G (n+1) (ct e c n) → Oks G (n+1) (sz e)
theorem ok_pk {a b : Expr} (ha : Rk G a) (hb : Rk G b) {c m j : ℕ} (hm : 4 ≤ m) (hc : Bd G c) (sm : sg G m = .a) (L : Ld G (m+1) (pk (ct a) (ct b) (sz a) c m j)) :
    Oks G (m+1) (7+6*j+sz a+sz b) := by
  simp only [pk, ld_app, pd_len, Ld, List.length_append, List.length_cons, ct_len] at L
  obtain ⟨⟨L₁, ea, L₂⟩, eb, L₃⟩ := L
  have L₂ : Ld G (m+6+6*j+1) (ct a (m+4+6*j) (m+6+6*j)) := by convert L₂ using 1; omega
  have L₃ : Ld G (m+7+6*j+sz a+1) (ct b (m+2+6*j) (m+7+6*j+sz a)) := by convert L₃ using 1; omega
  have ea : G (m+6+6*j) = (.nc, m+4+6*j, 0) := by rw [← ea]; congr 1; omega
  have eb : G (m+7+6*j+sz a) = (.nb, m+2+6*j, 0) := by rw [← eb]; congr 1; omega
  obtain ⟨gc, gb⟩ := pd_get L₁
  have o₁ := ok_pd hc sm j L₁
  have o₂ : Ok G (m+6+6*j) := ok_mk ea (by omega) (sg_of (by omega) gc) (by simp [Fe, shl]) (by simp)
  have o₃ := ha _ _ (by omega) (by omega) (bd_of (by omega) gc (by simp)) (sg_of (by omega) ea) L₂
  have o₄ : Ok G (m+7+6*j+sz a) := ok_mk eb (by omega) (sg_of (by omega) gb) (by simp [Fe, shl]) (by simp)
  have o₅ := hb _ _ (by omega) (by omega) (bd_of (by omega) gb (by simp)) (sg_of (by omega) eb) L₃
  intro x l l'
  rcases lt_or_ge x (m+6+6*j) with h | h
  · exact o₁ x l (by omega)
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact o₂
  rcases lt_or_ge x (m+7+6*j+sz a) with h' | h'
  · exact o₃ x h (by omega)
  rcases Nat.eq_or_lt_of_le h' with rfl | h'
  · exact o₄
  · exact o₅ x h' (by omega)
theorem ct_head : ∀ (e : Expr) (c n : ℕ), ∃ T, ct e c n = (.a, n, c) :: T
  | .seed, _, _ => ⟨_, by rw [ct]⟩
  | .move _ a _ _, c, n => by obtain ⟨T, h⟩ := ct_head a c n; exact ⟨_, by simp only [ct, h]; rfl⟩
mutual
  theorem ok_ct {i : ℕ} : ∀ e : Expr, Printable i e → Rk G e
    | .seed, _ => by
      intro c n hn hc bc sn L
      simp only [ct, Ld] at L
      obtain ⟨e₁, e₂, e₃, e₄, _⟩ := L
      have o₁ : Ok G (n+1) := ok_mk e₁ (by omega) sn (by simpa [Fe, shl] using bc) (by simp)
      have o₂ : Ok G (n+1+1) := ok_mk e₂ (by omega) trivial (by simpa [Fe, shl] using bc) (by simp)
      have o₃ : Ok G (n+1+1+1) := ok_mk e₃ (by omega) (sg_of (by omega) e₂) (by
        simp only [Fe, shl]; exact .inr ⟨by omega, .inr (by rw [e₂]; simp [shl])⟩) (by simp)
      have o₄ : Ok G (n+1+1+1+1) := ok_mk e₄ (by omega) (sg_of (by omega) e₂) (by simp [Fe, shl]) (by simp)
      exact (((Oks.one o₁).app (.one o₂)).app (.one o₃)).app (.one o₄)
    | .move j a b s, hp => by
      intro c n hn hc bc sn L
      simp only [Printable] at hp
      have ha := ok_ct a hp.2.1
      have hb := ok_ct b hp.2.2.1
      simp only [ct, ld_app, Ld, List.length_append, List.length_cons, ct_len, pk_len (ct_len a) (ct_len b)] at L
      obtain ⟨⟨L₁, e, L₂⟩, L₃⟩ := L
      have o₁ := ha c n hn hc bc sn L₁
      have o₂ : Ok G (n+1+sz a) := ok_mk e (by omega) sn (by simpa [Fe, shl] using bc) (by simp)
      have o₃ := ok_pk ha hb (by omega) bc (sg_of (by omega) e) L₂
      have o₄ := ok_bk ha hb (j := j) s hp.2.2.2 c n (n+1+sz a+(8 + 6 * j + sz a + sz b)) hn (by omega) hc bc sn (by convert L₃ using 1; omega)
      intro x l l'
      simp only [sz] at l'
      rcases lt_or_ge x (n+1+sz a) with h | h
      · exact o₁ x l h
      rcases Nat.eq_or_lt_of_le h with rfl | h
      · exact o₂
      rcases lt_or_ge x (n+1+sz a+(8 + 6 * j + sz a + sz b)) with h' | h'
      · exact o₃ x h (by omega)
      · exact o₄ x h' (by omega)
  theorem ok_bk {i : ℕ} {a b : Expr} (ha : Rk G a) (hb : Rk G b) {j : ℕ} : ∀ s : Cnf, PrintableSum i s → ∀ c n q : ℕ, 4 ≤ n → n < q → c < n → Bd G c → sg G n = .n →
      Ld G q (bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c n q) → Oks G q (sb (8 + 6 * j + sz a + sz b) s)
    | [], _, _, _, _, _, _, _, _, _, _ => fun a l l' => by simp [sb] at l'; omega
    | (none, _) :: _, hp, _, _, _, _, _, _, _, _, _ => by simp [PrintableSum] at hp
    | (some u, f) :: s, hp, c, n, q, hn, hq, hc, bc, sn, L => by
      simp only [PrintableSum] at hp
      have hu := ok_ct u hp.1
      simp only [bk, ld_app, Ld, List.length_append, List.length_cons, ct_len, lr_len, pk_len (ct_len a) (ct_len b), List.cons_append] at L
      obtain ⟨e, ⟨⟨L₁, e', L₂⟩, L₃⟩, L₄⟩ := L
      have e' : G (q+(8 + 6 * j + sz a + sz b)) = (.n, q, 0) := by rw [← e']; congr 1; omega
      have L₂ : Ld G (q+(8 + 6 * j + sz a + sz b)+1) (ct u q (q+(8 + 6 * j + sz a + sz b))) := by convert L₂ using 1; omega
      have L₃ : Ld G (q+(8 + 6 * j + sz a + sz b)+1+sz u) (lr q (q+(8 + 6 * j + sz a + sz b)+1+sz u) (lk f.val)) := by convert L₃ using 1; omega
      have L₄ : Ld G (q+((8 + 6 * j + sz a + sz b)+(1+sz u+fsz (lk f.val)))) (bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c n (q+((8 + 6 * j + sz a + sz b)+(1+sz u+fsz (lk f.val))))) := by
        convert L₄ using 1; omega
      have sq : sg G q = .a := sg_of (by omega) e
      have o₀ : Ok G q := by
        refine ⟨by rw [e]; exact hq, by rw [e]; exact sn, by rw [e]; simpa [Fe, shl] using bc, fun _ => ⟨?_, q+(8 + 6 * j + sz a + sz b)+1, by omega, ?_⟩⟩
        · have L₁ := L₁
          rw [pk, List.append_assoc] at L₁
          rw [pd_one L₁]; rfl
        · obtain ⟨T, h⟩ := ct_head u q (q+(8 + 6 * j + sz a + sz b))
          rw [h] at L₂; rw [L₂.1]
      have o₁ := ok_pk ha hb (by omega) bc sq L₁
      have o₂ : Ok G (q+(8 + 6 * j + sz a + sz b)) := ok_mk e' (by omega) (.inr sq) (by simp [Fe, shl]) (by simp)
      have o₃ := hu _ _ (by omega) (by omega) (bd_of (by omega) e (by simp)) (sg_of (by omega) e') L₂
      have o₄ := ok_lr (lk f.val) q _ (pure_lk _) (by omega) (by omega) (.inr sq) L₃
      have o₅ := ok_bk ha hb (j := j) s hp.2 c n _ hn (by omega) hc bc sn L₄
      intro x l l'
      simp only [sb] at l'
      rcases Nat.eq_or_lt_of_le l with rfl | h
      · exact o₀
      rcases lt_or_ge x (q+(8 + 6 * j + sz a + sz b)) with h' | h'
      · exact o₁ x h (by omega)
      rcases Nat.eq_or_lt_of_le h' with rfl | h
      · exact o₂
      rcases lt_or_ge x (q+(8 + 6 * j + sz a + sz b)+1+sz u) with h' | h'
      · exact o₃ x h h'
      rcases lt_or_ge x (q+((8 + 6 * j + sz a + sz b)+(1+sz u+fsz (lk f.val)))) with h | h
      · exact o₄ x h' (by omega)
      · exact o₅ x h (by omega)
end

/-! ### The reader -/

def abs : ℕ → Pat → List (Shp × ℕ × ℕ) | _, [] => [] | n, r :: V => (shp r, nam n r, fe r) :: abs (n+1) V
def ab (r : Tr) : Shp × ℕ × ℕ := (shl r.1, r.2)
theorem any_fe {x : ℕ} : ∀ {Z : Pat} {W : List Tr} {n : ℕ}, abs n Z = W.map ab → Ld G n W → (Z.any (fun q => fe q = x) = true ↔ ∃ p, n ≤ p ∧ p < n + W.length ∧ (G p).2.2 = x)
  | [], [], n, _, _ => by simp; intro p h h'; omega
  | [], _ :: _, _, h, _ => by simp [abs] at h
  | _ :: _, [], _, h, _ => by simp [abs] at h
  | r :: Z, w :: W, n, h, L => by
    simp only [abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h
    obtain ⟨⟨_, h₁⟩, h₂⟩ := h
    have h₁ : fe r = w.2.2 := by rw [← h₁]
    rw [List.any_cons, Bool.or_eq_true, any_fe h₂ L.2]
    constructor
    · rintro (a | ⟨p, a, b, c⟩)
      · exact ⟨n, le_rfl, by simp, by rw [L.1, ← h₁]; simpa using a⟩
      · exact ⟨p, by omega, by simp; omega, c⟩
    · rintro ⟨p, a, b, c⟩
      rcases Nat.eq_or_lt_of_le a with rfl | a
      · left; rw [L.1, ← h₁] at c; simpa using c
      · exact .inr ⟨p, a, by simp at b; omega, c⟩

def nxt : Pat → Bool | [] => false | q :: _ => shp q = .n
theorem kid_nxt (a : ℕ) (r : Row × ℕ) (t : Shp) (Z : Pat) : isKid a r t Z = (decide (shp r = .a) && decide (t = .n) && nxt Z && Z.any (fun q => decide (fe q = a))) := by
  cases Z <;> rfl
theorem run_eq {N : ℕ} (hN : ∀ p, N ≤ p → (G p).2.2 = 0) : ∀ (Z : Pat) (W : List Tr) (H : List Shp) (st : List Ent), abs (H.length+4) Z = W.map ab → Ld G (H.length+4) W →
    H.length + 4 + W.length = N → (∀ x, x < H.length + 4 → look H x = sg G x) → Oks G (H.length+4) W.length → run H st Z = runL (H.length+4) st W
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _, _ => by simp [abs] at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp [abs] at h
  | r :: Z, (l, x, f) :: W, H, st, h, L, e, hH, O => by
    simp only [abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := h
    obtain ⟨L₁, L₂⟩ := L
    have o := O (H.length+4) le_rfl (by simp)
    have ox := o.lt
    have of := o.fit
    have ok := o.kid
    rw [L₁] at ox of ok
    have nx : nxt Z = true → shl (G (H.length+4+1)).1 = .n := by
      match Z, W, h₄, L₂ with
      | [], _, _, _ => intro c; cases c
      | q :: Z, [], h, _ => simp [abs] at h
      | q :: Z, w :: W, h, L => simp only [abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h; intro c; rw [L.1, ← h.1.1]; simpa [nxt] using c
    have nx' : W ≠ [] → shl (G (H.length+4+1)).1 = .n → nxt Z = true := by
      match Z, W, h₄, L₂ with
      | [], [], _, _ => intro c; exact (c rfl).elim
      | [], _ :: _, h, _ => simp [abs] at h
      | q :: Z, [], h, _ => simp [abs] at h
      | q :: Z, w :: W, h, L => simp only [abs, List.map_cons, List.cons.injEq, ab, Prod.mk.injEq] at h; intro _ c; rw [L.1, ← h.1.1] at c; simpa [nxt] using c
    have ht : look H x = sg G x := hH x ox
    have hl : lab (shp r) (look H (nam (H.length+4) r)) (isKid (H.length+4) r (look H (nam (H.length+4) r)) Z) = l := by
      rw [h₂, ht, kid_nxt, h₁]
      cases l <;> simp only [Fit] at of
      case n => rcases of with e | e <;> simp [e, shl, lab]
      case nc => simp [of, shl, lab]
      case nb => simp [of, shl, lab]
      case g => simp [of, shl, lab]
      case b => simp [shl, lab]
      case c => simp [shl, lab]
      case a =>
        have : ¬ (nxt Z = true ∧ Z.any (fun q => fe q = H.length+4) = true) := by
          rintro ⟨a, b⟩
          have a := nx a
          obtain ⟨p, c, d, e⟩ := (any_fe h₄ L₂).mp b
          have k := (O p (by omega) (by simp; omega)).fe
          rw [Fe, e] at k
          split at k
          · omega
          · rcases k with k | ⟨_, k | k⟩
            · omega
            · exact k (by rw [L₁])
            · exact k a
        have z : (nxt Z && Z.any (fun q => decide (fe q = H.length+4))) = false := by rw [Bool.eq_false_iff, Ne, Bool.and_eq_true]; exact this
        rw [of]
        simp only [shl, decide_true, Bool.true_and, z]; rfl
      case k =>
        obtain ⟨a, p, b, c⟩ := ok rfl
        have pN : p < N := by by_contra d; rw [hN p (by omega)] at c; omega
        simp only [List.length_cons] at e
        have w : W ≠ [] := by rintro rfl; simp at e; omega
        have a := nx' w a
        have b := (any_fe h₄ L₂).mpr ⟨p, by omega, by omega, c⟩
        rw [of, a, b]; rfl
    rw [run, runL]
    simp only [hl]
    rw [h₂]
    congr 1
    have hs : sg G (H.length+4) = shl l := sg_of (by omega) L₁
    have := run_eq hN Z W (H ++ [shp r]) (ent (H.length+4) l (st.dropWhile fun e => decide (x < e.pl)) :: st.dropWhile fun e => decide (x < e.pl))
      (by simpa [Nat.add_right_comm] using h₄) (by simpa [Nat.add_right_comm] using L₂) (by simp at e ⊢; omega) (by
        intro y hy
        simp only [List.length_append, List.length_singleton] at hy
        rcases Nat.lt_or_ge y (H.length+4) with c | c
        · rw [← hH y c, look, look]
          split
          · rfl
          · rw [List.getD_append _ _ _ _ (by omega)]
        · obtain rfl : y = H.length+4 := by omega
          rw [hs, look, if_neg (by omega), h₁]; simp) (by
        intro y c d
        simp only [List.length_append, List.length_singleton] at c d
        exact O y (by omega) (by simp; omega))
    rw [this]; simp [Nat.add_right_comm]

theorem ld_getD (W : List Tr) (d : Tr) : ∀ (L : List Tr) (n : ℕ), W.drop n = L → Ld (fun a => W.getD (a-4) d) (n+4) L
  | [], _, _ => trivial
  | r :: L, n, h => by
    refine ⟨?_, ?_⟩
    · have : W[n]? = some r := by rw [← List.head?_drop, h]; rfl
      simp [List.getD, this]
    · have := ld_getD W d L (n+1) (by rw [← List.drop_drop, h]; rfl)
      rwa [Nat.add_right_comm] at this
/-- **Lemma S**, for a tape whose rows have the shapes, names and first entries of the described rows. -/
theorem read_of {i : ℕ} {e : Expr} (hp : Printable i e) {U : Pat} (h : abs 4 (U.drop 3) = ((.n, 3, 0) :: ct e 3 4 : List Tr).map ab) : read U = fl 0 (.cons .n (cE e) .nil) := by
  rw [← run_all hp, read]
  generalize hW : ((.n, 3, 0) :: ct e 3 4 : List Tr) = W at h
  have L := ld_getD W (.n, 0, 0) W 0 rfl
  have L' : Ld (fun a => W.getD (a-4) (.n, 0, 0)) 4 ((.n, 3, 0) :: ct e 3 4) := by rw [hW]; exact L
  have o₁ : Oks (fun a => W.getD (a-4) (.n, 0, 0)) 4 1 := .one (ok_mk L'.1 (by omega) (.inl (by simp [sg])) (by simp [Fe, shl]) (by simp))
  have o₂ := ok_ct e hp 3 4 le_rfl (by omega) (.inl rfl) (sg_of (r := (.n, 3, 0)) le_rfl L'.1) L'.2
  refine run_eq (N := 4 + W.length) ?_ (U.drop 3) W [] [] h L (by simp) (by intro x hx; simp at hx; simp [look, sg, hx]) ?_
  · intro p hp
    simp [List.getD, List.getElem?_eq_none (show W.length ≤ p - 4 by omega)]
  · have : W.length = 1 + sz e := by rw [← hW]; simp [ct_len]; omega
    rw [this]; exact o₁.app o₂

end LogicUnity.CrossRepo.MixedRows
