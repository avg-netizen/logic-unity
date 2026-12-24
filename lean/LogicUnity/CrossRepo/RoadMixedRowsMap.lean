import LogicUnity.CrossRepo.RoadMixedRowsForest

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 5: maps of positions are maps of forests

`fl d F`: the rows of the forest F with depth and label, the roots at the depth d. **`inc_iff`**: a map of positions (`IsMap`) from `fl 0 F` to `fl 0 G` exists iff `Inc true F G`,
if no root of F has a direct label. With the test `incB` for `Inc` the relation of part 1 is decidable on such rows.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open Frt

abbrev Ls := List (ℕ × Lab)
def fl (d : ℕ) : Frt → Ls | .nil => [] | .cons l k r => ((d, l) :: fl (d+1) k) ++ fl d r
theorem fl_app (d : ℕ) : ∀ F G : Frt, fl d (F ++ G) = fl d F ++ fl d G
  | .nil, _ => rfl
  | .cons l k r, G => by rw [cons_app, fl, fl, fl_app d r G, List.append_assoc]

/-! ### Depth, label and section in a part of the list -/

theorem get_l {A B : Ls} {i : ℕ} (h : i < A.length) : (A ++ B).getD i (0, .n) = A.getD i (0, .n) := by simp [List.getD, List.getElem?_append_left h]
theorem get_r {A B : Ls} {i : ℕ} : (A ++ B).getD (A.length + i) (0, .n) = B.getD i (0, .n) := by simp [List.getD, List.getElem?_append_right]
theorem dep_l {A B : Ls} {i : ℕ} (h : i < A.length) : dep (A ++ B) i = dep A i := by rw [dep, get_l h]; rfl
theorem dep_r {A B : Ls} {i : ℕ} : dep (A ++ B) (A.length + i) = dep B i := by rw [dep, get_r]; rfl
theorem lb_l {A B : Ls} {i : ℕ} (h : i < A.length) : lb (A ++ B) i = lb A i := by rw [lb, get_l h]; rfl
theorem lb_r {A B : Ls} {i : ℕ} : lb (A ++ B) (A.length + i) = lb B i := by rw [lb, get_r]; rfl
theorem sec_l {A B : Ls} {i j : ℕ} (h : j < A.length) : Sec (A ++ B) i j ↔ Sec A i j := by
  refine and_congr_right fun l => forall_congr' fun t => forall_congr' fun a => forall_congr' fun b => ?_
  rw [dep_l (by omega), dep_l (by omega)]
theorem sec_r {A B : Ls} {i j : ℕ} : Sec (A ++ B) (A.length + i) (A.length + j) ↔ Sec B i j := by
  constructor
  · rintro ⟨a, b⟩
    refine ⟨by omega, fun t c d => ?_⟩
    have := b (A.length + t) (by omega) (by omega)
    rwa [dep_r, dep_r] at this
  · rintro ⟨a, b⟩
    refine ⟨by omega, fun t c d => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ u, t = A.length + u := ⟨t - A.length, by omega⟩
    rw [dep_r, dep_r]; exact b t (by omega) (by omega)
/-- All depths are ≥ d. -/
def Ge (d : ℕ) (X : Ls) : Prop := ∀ i, i < X.length → d ≤ dep X i
theorem sec_x {d : ℕ} {A B : Ls} {i j : ℕ} (h : Ge d A) (hi : i < A.length) (hB : dep B 0 ≤ d) : ¬ Sec (A ++ B) i (A.length + j) := by
  rintro ⟨_, b⟩
  have := b (A.length + 0) (by omega) (by omega)
  rw [dep_r, dep_l hi] at this
  have := h i hi; omega
theorem ge_app {d : ℕ} {A B : Ls} (h : Ge d A) (k : Ge d B) : Ge d (A ++ B) := by
  intro i l
  rcases lt_or_ge i A.length with c | c
  · rw [dep_l c]; exact h i c
  · obtain ⟨t, rfl⟩ : ∃ u, i = A.length + u := ⟨i - A.length, by omega⟩
    rw [dep_r]; exact k t (by simp at l; omega)
theorem ge_one {d : ℕ} {l : Lab} : Ge d [(d, l)] := by
  intro i h; simp at h; subst h; exact le_rfl
theorem Ge.mono {d e : ℕ} {X : Ls} (h : Ge e X) (l : d ≤ e) : Ge d X := fun i k => l.trans (h i k)
theorem ge_fl : ∀ (d : ℕ) (F : Frt), Ge d (fl d F)
  | _, .nil => fun _ h => by simp [fl] at h
  | d, .cons l k r => by
    rw [fl, ← List.singleton_append]
    exact ge_app (ge_app ge_one ((ge_fl (d+1) k).mono (by omega))) (ge_fl d r)
theorem hd_fl (d : ℕ) : ∀ F : Frt, dep (fl d F) 0 ≤ d
  | .nil => Nat.zero_le _
  | .cons _ _ _ => le_rfl

/-! ### Maps -/

/-- A map of positions; d and e are the depths of the roots, s says whether a direct root may go to a root. -/
structure LM (s : Bool) (d e : ℕ) (X Y : Ls) (f : ℕ → ℕ) : Prop where
  bd : ∀ i, i < X.length → f i < Y.length
  lt : ∀ i j, i < j → j < X.length → f i < f j
  lb : ∀ i, i < X.length → lb Y (f i) = lb X i
  sec : ∀ i j, i < X.length → j < X.length → (Sec X i j ↔ Sec Y (f i) (f j))
  par : ∀ i j, i < X.length → j < X.length → (MixedRows.lb X j).dir = true → Sec X i j → dep X j = dep X i + 1 → dep Y (f j) = dep Y (f i) + 1
  rt : ∀ i, i < X.length → (MixedRows.lb X i).dir = true → dep X i = d → s = true ∧ dep Y (f i) = e

/-- Two maps side by side. -/
def glue (m m' : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ := if i < m then f i else m' + g (i - m)
theorem glue_l {m m' : ℕ} {f g : ℕ → ℕ} {i : ℕ} (h : i < m) : glue m m' f g i = f i := if_pos h
theorem glue_r {m m' : ℕ} {f g : ℕ → ℕ} {i : ℕ} : glue m m' f g (m + i) = m' + g i := by simp [glue]
theorem cut_at (m i : ℕ) : i < m ∨ ∃ t, i = m + t := by
  rcases lt_or_ge i m with h | h
  · exact .inl h
  · exact .inr ⟨i - m, by omega⟩
theorem LM.app {s : Bool} {d e : ℕ} {A A' B B' : Ls} {f g : ℕ → ℕ} (h : LM s d e A A' f) (k : LM s d e B B' g) (a : Ge d A) (a' : Ge e A') (b : dep B 0 ≤ d) (b' : dep B' 0 ≤ e) :
    LM s d e (A ++ B) (A' ++ B') (glue A.length A'.length f g) := by
  constructor
  · intro i l
    rcases cut_at A.length i with c | ⟨t, rfl⟩
    · rw [glue_l c]; have := h.bd i c; simp; omega
    · rw [glue_r]; have := k.bd t (by simp at l; omega); simp; omega
  · intro i j l m
    rcases cut_at A.length i with c | ⟨t, rfl⟩ <;> rcases cut_at A.length j with c' | ⟨t', rfl⟩
    · rw [glue_l c, glue_l c']; exact h.lt i j l c'
    · rw [glue_l c, glue_r]; have := h.bd i c; omega
    · omega
    · rw [glue_r, glue_r]; have := k.lt t t' (by omega) (by simp at m; omega); omega
  · intro i l
    rcases cut_at A.length i with c | ⟨t, rfl⟩
    · rw [glue_l c, lb_l (h.bd i c), lb_l c]; exact h.lb i c
    · rw [glue_r, lb_r, lb_r]; exact k.lb t (by simp at l; omega)
  · intro i j l m
    rcases cut_at A.length i with c | ⟨t, rfl⟩ <;> rcases cut_at A.length j with c' | ⟨t', rfl⟩
    · rw [glue_l c, glue_l c', sec_l c', sec_l (h.bd j c')]; exact h.sec i j c c'
    · rw [glue_l c, glue_r]; exact iff_of_false (sec_x a c b) (sec_x a' (h.bd i c) b')
    · rw [glue_r, glue_l c']; exact iff_of_false (fun x => by have := x.1; omega) (fun x => by have := x.1; have := h.bd j c'; omega)
    · rw [glue_r, glue_r, sec_r, sec_r]; exact k.sec t t' (by simp at l; omega) (by simp at m; omega)
  · intro i j l m
    rcases cut_at A.length i with c | ⟨t, rfl⟩ <;> rcases cut_at A.length j with c' | ⟨t', rfl⟩
    · rw [glue_l c, glue_l c', lb_l c', sec_l c', dep_l c, dep_l c', dep_l (h.bd i c), dep_l (h.bd j c')]; exact h.par i j c c'
    · exact fun _ x => (sec_x a c b x).elim
    · exact fun _ x => by have := x.1; omega
    · rw [glue_r, glue_r, sec_r, lb_r, dep_r, dep_r, dep_r, dep_r]; exact k.par t t' (by simp at l; omega) (by simp at m; omega)
  · intro i l
    rcases cut_at A.length i with c | ⟨t, rfl⟩
    · rw [glue_l c, lb_l c, dep_l c, dep_l (h.bd i c)]; exact h.rt i c
    · rw [glue_r, lb_r, dep_r, dep_r]; exact k.rt t (by simp at l; omega)

theorem sec_0 {d : ℕ} {l : Lab} {K : Ls} {j : ℕ} (h : Ge (d+1) K) (hj : j < K.length) : Sec ((d, l) :: K) 0 (j+1) := by
  refine ⟨by omega, fun t a b => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  exact h t (by omega)
theorem sec_s {x : ℕ × Lab} {K : Ls} {i j : ℕ} : Sec (x :: K) (i+1) (j+1) ↔ Sec K i j := by
  have := sec_r (A := [x]) (B := K) (i := i) (j := j)
  simpa [Nat.add_comm 1] using this
theorem dep_s {x : ℕ × Lab} {K : Ls} {i : ℕ} : dep (x :: K) (i+1) = dep K i := rfl
theorem lb_s {x : ℕ × Lab} {K : Ls} {i : ℕ} : lb (x :: K) (i+1) = lb K i := rfl
def sh1 (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | i+1 => f i + 1
theorem LM.node {s : Bool} {d e : ℕ} {l : Lab} {K K' : Ls} {f : ℕ → ℕ} (h : LM true (d+1) (e+1) K K' f) (a : Ge (d+1) K) (a' : Ge (e+1) K') (hl : l.dir = true → s = true) :
    LM s d e ((d, l) :: K) ((e, l) :: K') (sh1 f) := by
  constructor
  · rintro (_ | i) l
    · simp [sh1]
    · simpa [sh1] using h.bd i (by simpa using l)
  · rintro (_ | i) (_ | j) l m
    · omega
    · simp [sh1]
    · omega
    · simpa [sh1] using h.lt i j (by omega) (by simpa using m)
  · rintro (_ | i) l
    · rfl
    · exact h.lb i (by simpa using l)
  · rintro (_ | i) (_ | j) l m
    · exact iff_of_false (fun x => by have := x.1; omega) (fun x => by have := x.1; simp [sh1] at this)
    · simp only [List.length_cons, Nat.add_lt_add_iff_right] at m
      exact iff_of_true (sec_0 a m) (sec_0 a' (h.bd j m))
    · exact iff_of_false (fun x => by have := x.1; omega) (fun x => by have := x.1; simp [sh1] at this)
    · rw [sh1, sh1, sec_s, sec_s]; exact h.sec i j (by simpa using l) (by simpa using m)
  · rintro (_ | i) (_ | j) l m
    · exact fun _ x => by have := x.1; omega
    · intro u _ w
      exact (h.rt j (by simpa using m) u w).2
    · exact fun _ x => by have := x.1; omega
    · rw [sh1, sh1, sec_s, dep_s, dep_s, dep_s, dep_s, lb_s]; exact h.par i j (by simpa using l) (by simpa using m)
  · rintro (_ | i) l
    · exact fun u _ => ⟨hl u, rfl⟩
    · intro _ w
      have := a i (by simpa using l); rw [dep_s] at w; omega
theorem LM.under {s : Bool} {d e : ℕ} {l : Lab} {X K' : Ls} {f : ℕ → ℕ} (h : LM false d (e+1) X K' f) : LM s d e X ((e, l) :: K') (fun i => f i + 1) := by
  constructor
  · intro i l; simpa using h.bd i l
  · intro i j l m; simpa using h.lt i j l m
  · intro i l; exact h.lb i l
  · intro i j l m; rw [sec_s]; exact h.sec i j l m
  · intro i j l m; rw [dep_s, dep_s]; exact h.par i j l m
  · intro i l u w; cases (h.rt i l u w).1
theorem LM.nil {s : Bool} {d e : ℕ} {Y : Ls} : LM s d e [] Y id := by constructor <;> intro i <;> simp

theorem lm_of_inc {s : Bool} {F G : Frt} (h : Inc s F G) : ∀ d e : ℕ, ∃ f, LM s d e (fl d F) (fl e G) f := by
  induction h with
  | nil => exact fun _ _ => ⟨id, .nil⟩
  | mat a _ _ i i' =>
    intro d e
    obtain ⟨f, h⟩ := i (d+1) (e+1)
    obtain ⟨g, k⟩ := i' d e
    refine ⟨_, (h.node (ge_fl _ _) (ge_fl _ _) a).app k ?_ ?_ (hd_fl _ _) (hd_fl _ _)⟩
    · exact ge_app ge_one ((ge_fl _ _).mono (by omega))
    · exact ge_app ge_one ((ge_fl _ _).mono (by omega))
  | down z _ _ i i' =>
    intro d e
    obtain ⟨f, h⟩ := i d (e+1)
    obtain ⟨g, k⟩ := i' d e
    subst z
    rw [fl_app]
    exact ⟨_, h.under.app k (ge_fl _ _) (ge_app ge_one ((ge_fl _ _).mono (by omega))) (hd_fl _ _) (hd_fl _ _)⟩

/-- The map on a part of the rows. -/
theorem LM.seg {s s' : Bool} {d e d' e' : ℕ} {A B C A' B' C' : Ls} {f : ℕ → ℕ} (h : LM s d e (A ++ B ++ C) (A' ++ B' ++ C') f)
    (im : ∀ i, i < B.length → A'.length ≤ f (A.length + i) ∧ f (A.length + i) < A'.length + B'.length)
    (rt : ∀ i, i < B.length → (MixedRows.lb B i).dir = true → dep B i = d' → s' = true ∧ dep B' (f (A.length + i) - A'.length) = e') :
    LM s' d' e' B B' (fun i => f (A.length + i) - A'.length) := by
  have G : ∀ i, i < B.length → ∃ t, t < B'.length ∧ f (A.length + i) = A'.length + t := fun i l =>
    ⟨f (A.length + i) - A'.length, by have := im i l; omega, by have := im i l; omega⟩
  have L : ∀ {i}, i < B.length → A.length + i < (A ++ B ++ C).length := fun l => by simp; omega
  have D : ∀ {A B C : Ls} {i}, i < B.length → dep (A ++ B ++ C) (A.length + i) = dep B i := fun l => by rw [dep_l (by simp; omega), dep_r]
  have E : ∀ {A B C : Ls} {i}, i < B.length → MixedRows.lb (A ++ B ++ C) (A.length + i) = MixedRows.lb B i := fun l => by rw [lb_l (by simp; omega), lb_r]
  have S : ∀ {A B C : Ls} {i j}, j < B.length → (Sec (A ++ B ++ C) (A.length + i) (A.length + j) ↔ Sec B i j) := fun l => by rw [sec_l (by simp; omega), sec_r]
  constructor
  · intro i l; obtain ⟨t, a, b⟩ := G i l; simp only [b]; omega
  · intro i j l m
    have := h.lt (A.length + i) (A.length + j) (by omega) (L m)
    have := im i (by omega); have := im j m
    show f (A.length + i) - A'.length < f (A.length + j) - A'.length
    omega
  · intro i l
    obtain ⟨t, a, b⟩ := G i l
    have := h.lb _ (L l)
    rw [b, E a, E l] at this
    simpa [b] using this
  · intro i j l m
    obtain ⟨t, a, b⟩ := G i l
    obtain ⟨t', a', b'⟩ := G j m
    have := h.sec _ _ (L l) (L m)
    rw [b, b', S m, S a'] at this
    simpa [b, b'] using this
  · intro i j l m
    obtain ⟨t, a, b⟩ := G i l
    obtain ⟨t', a', b'⟩ := G j m
    have := h.par _ _ (L l) (L m)
    rw [b, b', S m, D l, D m, D a, D a', E m] at this
    simpa [b, b'] using this
  · exact rt

/-- The first trees whose rows go to places below c. -/
theorem cut_trees {f : ℕ → ℕ} {c : ℕ} {X : Ls} (d : ℕ) : ∀ (F : Frt) (o : ℕ), (∀ i j, i < j → j < o + (fl d F).length → f i < f j) →
    (∀ i j, i < (fl d F).length → j < (fl d F).length → Sec (fl d F) i j → f (o+i) < c → f (o+j) < c) →
    ∃ P Q, F = P ++ Q ∧ (∀ i, i < (fl d P).length → f (o+i) < c) ∧ ∀ i, i < (fl d Q).length → c ≤ f (o + (fl d P).length + i)
  | .nil, _, _, _ => ⟨.nil, .nil, rfl, fun i h => by simp [fl] at h, fun i h => by simp [fl] at h⟩
  | .cons l k r, o, m, h => by
    rcases lt_or_ge (f o) c with a | a
    · have T : ∀ i, i < (fl (d+1) k).length + 1 → f (o+i) < c := by
        rintro (_ | i) b
        · exact a
        · refine h 0 (i+1) (by simp [fl]) (by simp [fl]; omega) ?_ a
          rw [fl, sec_l (by simpa using b)]
          exact sec_0 (ge_fl _ _) (by omega)
      obtain ⟨P, Q, rfl, u, v⟩ := cut_trees (X := X) d r (o + ((d, l) :: fl (d+1) k).length) (fun i j a b => m i j a (by simp [fl] at b ⊢; omega)) (by
        intro i j a b x y
        rw [Nat.add_assoc] at y ⊢
        refine h _ _ (by simp [fl] at a ⊢; omega) (by simp [fl] at b ⊢; omega) ?_ y
        rw [fl, sec_r]; exact x)
      refine ⟨.cons l k P, Q, rfl, ?_, ?_⟩
      · intro i b
        rcases cut_at ((d, l) :: fl (d+1) k).length i with e | ⟨t, rfl⟩
        · exact T i (by simpa using e)
        · rw [← Nat.add_assoc]; exact u t (by simp [fl] at b ⊢; omega)
      · intro i b
        have := v i b
        simp only [fl, List.length_append] at this ⊢
        rwa [← Nat.add_assoc]
    · refine ⟨.nil, .cons l k r, rfl, fun i h => by simp [fl] at h, fun i b => ?_⟩
      simp only [fl, List.length_nil, Nat.add_zero]
      rcases i with _ | i
      · exact a
      · exact a.trans (m o (o + (i+1)) (by omega) (by omega)).le

theorem inc_of_lm : ∀ {G F : Frt} {s : Bool} {d e : ℕ} {f : ℕ → ℕ}, LM s d e (fl d F) (fl e G) f → Inc s F G
  | _, .nil, _, _, _, _, _ => .nil _ _
  | .nil, .cons l k r, _, _, _, _, h => by have := h.bd 0 (by simp [fl]); simp [fl] at this
  | .cons l' k' r', .cons l k r, s, d, e, f, h => by
    by_cases z : f 0 = 0
    · -- the first row goes to the first row
      have h0 := h.lb 0 (by simp [fl])
      rw [z] at h0
      have hl : l' = l := h0
      subst hl
      have hd : l'.dir = true → s = true := fun u => (h.rt 0 (by simp [fl]) u rfl).1
      have kin : ∀ i, i < (fl (d+1) k).length → 1 ≤ f (1+i) ∧ f (1+i) < 1 + (fl (e+1) k').length := by
        intro i l
        have a := (h.sec 0 (i+1) (by simp [fl]) (by simp [fl]; omega)).mp (by rw [fl, sec_l (by simpa using l)]; exact sec_0 (ge_fl _ _) l)
        rw [z] at a
        rw [Nat.add_comm 1 i]
        refine ⟨a.1, ?_⟩
        by_contra b
        obtain ⟨t, ht⟩ : ∃ t, f (i+1) = ((e, l') :: fl (e+1) k').length + t := ⟨f (i+1) - ((e, l') :: fl (e+1) k').length, by simp; omega⟩
        rw [ht, fl] at a
        exact sec_x (d := e) (ge_app ge_one ((ge_fl (e+1) k').mono (by omega))) (by simp) (hd_fl _ _) a
      have rin : ∀ i, i < (fl d r).length → 1 + (fl (e+1) k').length ≤ f (1 + (fl (d+1) k).length + i) := by
        intro i l
        by_contra b
        have c : 0 < f (1 + (fl (d+1) k).length + i) := by have := h.lt 0 (1 + (fl (d+1) k).length + i) (by omega) (by simp [fl]; omega); omega
        have a : Sec (fl e (.cons l' k' r')) (f 0) (f (1 + (fl (d+1) k).length + i)) := by
          rw [z]
          obtain ⟨t, ht⟩ : ∃ t, f (1 + (fl (d+1) k).length + i) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos c).symm⟩
          rw [ht] at b ⊢
          rw [fl, sec_l (by simp; omega)]
          exact sec_0 (ge_fl _ _) (by omega)
        have a := (h.sec 0 _ (by simp [fl]) (by simp [fl]; omega)).mpr a
        have : 1 + (fl (d+1) k).length + i = ((d, l') :: fl (d+1) k).length + i := by simp; omega
        rw [this, fl] at a
        exact sec_x (d := d) (ge_app ge_one ((ge_fl (d+1) k).mono (by omega))) (by simp) (hd_fl _ _) a
      refine .mat hd ?_ ?_
      · refine inc_of_lm (d := d+1) (e := e+1) (LM.seg (A := [(d, l')]) (A' := [(e, l')]) (C := fl d r) (C' := fl e r') h kin ?_)
        intro i l u w
        refine ⟨rfl, ?_⟩
        have a := h.par 0 (i+1) (by simp [fl]) (by simp [fl]; omega) (by rw [fl, lb_l (by simpa using l)]; exact u) (by rw [fl, sec_l (by simpa using l)]; exact sec_0 (ge_fl _ _) l)
          (by rw [fl, dep_l (by simpa using l), dep_l (by simp)]; exact w)
        have b := kin i l
        rw [Nat.add_comm 1 i] at b
        rw [z] at a
        obtain ⟨t, ht⟩ : ∃ t, f (i+1) = t + 1 := ⟨f (i+1) - 1, by omega⟩
        simp only [List.length_singleton, Nat.add_comm 1 i, ht, Nat.add_sub_cancel]
        rw [ht, fl, dep_l (by simp; omega), dep_l (by simp)] at a
        exact a
      · have hh : LM s d e (((d, l') :: fl (d+1) k) ++ fl d r ++ []) (((e, l') :: fl (e+1) k') ++ fl e r' ++ []) f := by simpa [fl] using h
        have bb : ∀ i, i < (fl d r).length → f (((d, l') :: fl (d+1) k).length + i) < ((e, l') :: fl (e+1) k').length + (fl e r').length := by
          intro i l; have := hh.bd (((d, l') :: fl (d+1) k).length + i) (by simp; omega); simp at this ⊢; omega
        refine inc_of_lm (d := d) (e := e) (LM.seg hh (fun i l => ⟨by have := rin i l; rw [show ((d, l') :: fl (d+1) k).length + i = 1 + (fl (d+1) k).length + i by simp; omega]; simp; omega, bb i l⟩) ?_)
        intro i l u w
        have a := h.rt (((d, l') :: fl (d+1) k).length + i) (by simp [fl]; omega) (by rw [fl, lb_r]; exact u) (by rw [fl, dep_r]; exact w)
        refine ⟨a.1, ?_⟩
        have b := rin i l
        obtain ⟨t, ht⟩ : ∃ t, f (((d, l') :: fl (d+1) k).length + i) = ((e, l') :: fl (e+1) k').length + t :=
          ⟨f (((d, l') :: fl (d+1) k).length + i) - ((e, l') :: fl (e+1) k').length, by rw [show ((d, l') :: fl (d+1) k).length + i = 1 + (fl (d+1) k).length + i by simp; omega]; simp; omega⟩
        rw [ht, Nat.add_sub_cancel_left]
        have a := a.2
        rwa [ht, fl, dep_r] at a
    · -- the first row goes further
      have pos : ∀ i, i < (fl d (.cons l k r)).length → 1 ≤ f i := by
        intro i l
        rcases i with _ | i
        · omega
        · have := h.lt 0 (i+1) (by omega) l; omega
      obtain ⟨P, Q, e₀, u, v⟩ := cut_trees (X := []) (f := f) (c := 1 + (fl (e+1) k').length) d (.cons l k r) 0 (fun i j a b => h.lt i j a (by omega)) (by
        intro i j a b x y
        rw [Nat.zero_add] at y ⊢
        have x := (h.sec i j a b).mp x
        by_contra w
        obtain ⟨t, ht⟩ : ∃ t, f j = ((e, l') :: fl (e+1) k').length + t := ⟨f j - ((e, l') :: fl (e+1) k').length, by simp; omega⟩
        rw [ht, fl] at x
        exact sec_x (d := e) (ge_app ge_one ((ge_fl (e+1) k').mono (by omega))) (by simp; omega) (hd_fl _ _) x)
      rw [e₀] at h pos ⊢
      rw [fl_app] at h pos
      have len : ∀ {i}, i < (fl d P).length → i < (fl d P ++ fl d Q).length := fun l => by simp; omega
      refine .down rfl ?_ ?_
      · have hh : LM s d e ([] ++ fl d P ++ fl d Q) ([(e, l')] ++ fl (e+1) k' ++ fl e r') f := by simpa [fl] using h
        refine inc_of_lm (d := d) (e := e+1) (LM.seg hh ?_ ?_)
        · intro i l
          have a := u i l
          have b := pos i (len l)
          simp only [List.length_nil, Nat.zero_add, List.length_singleton] at a ⊢
          exact ⟨b, a⟩
        · intro i l x w
          exfalso
          have a := (h.rt i (len l) (by rw [lb_l l]; exact x) (by rw [dep_l l]; exact w)).2
          have b := pos i (len l)
          have c := u i l
          rw [Nat.zero_add] at c
          obtain ⟨t, ht⟩ : ∃ t, f i = t + 1 := ⟨f i - 1, by omega⟩
          rw [ht, fl, dep_l (by simp; omega), dep_s] at a
          have := ge_fl (e+1) k' t (by omega)
          omega
      · have hh : LM s d e (fl d P ++ fl d Q ++ []) (((e, l') :: fl (e+1) k') ++ fl e r' ++ []) f := by simpa [fl] using h
        have v' : ∀ i, i < (fl d Q).length → ∃ t, t < (fl e r').length ∧ f ((fl d P).length + i) = ((e, l') :: fl (e+1) k').length + t := by
          intro i l
          have a := v i l
          rw [Nat.zero_add] at a
          have b := hh.bd ((fl d P).length + i) (by simp; omega)
          refine ⟨f ((fl d P).length + i) - ((e, l') :: fl (e+1) k').length, ?_, ?_⟩ <;> simp at a b ⊢ <;> omega
        refine inc_of_lm (d := d) (e := e) (LM.seg hh (fun i l => by obtain ⟨t, a, b⟩ := v' i l; rw [b]; omega) ?_)
        intro i l x w
        obtain ⟨t, a, b⟩ := v' i l
        have c := h.rt ((fl d P).length + i) (by simp; omega) (by rw [lb_r]; exact x) (by rw [dep_r]; exact w)
        refine ⟨c.1, ?_⟩
        have c := c.2
        rw [b, fl, dep_r] at c
        rw [b, Nat.add_sub_cancel_left]; exact c
termination_by G => G

/-! ### The parent from the depths -/

theorem step_fl : ∀ (F : Frt) (d i : ℕ), i + 1 < (fl d F).length → dep (fl d F) (i+1) ≤ dep (fl d F) i + 1
  | .nil, _, _, h => by simp [fl] at h
  | .cons l k r, d, i, h => by
    rw [fl] at h ⊢
    rcases cut_at ((d, l) :: fl (d+1) k).length (i+1) with c | ⟨t, e⟩
    · rw [dep_l c, dep_l (by omega)]
      rcases i with _ | i
      · exact hd_fl (d+1) k
      · exact step_fl k (d+1) i (by simpa using c)
    · rcases t with _ | t
      · rw [e, dep_r]
        have := hd_fl d r
        have := (ge_app (A := [(d, l)]) (B := fl (d+1) k) ge_one ((ge_fl (d+1) k).mono (by omega))) i (by simp at e ⊢; omega)
        rw [dep_l (by omega)]
        exact (hd_fl d r).trans (this.trans (Nat.le_succ _))
      · obtain rfl : i = ((d, l) :: fl (d+1) k).length + t := by omega
        rw [Nat.add_assoc, dep_r, dep_r]
        exact step_fl r d t (by simp at h ⊢; omega)
theorem par_of {X : Ls} {i j : ℕ} (h : Sec X i j) (e : dep X j = dep X i + 1) : Par X i j :=
  ⟨h, fun t a b c => by have := h.2 t a b.le; have := c.2 j b le_rfl; omega⟩
theorem dep_of {X : Ls} (st : ∀ i, i + 1 < X.length → dep X (i+1) ≤ dep X i + 1) {i j : ℕ} (hj : j < X.length) (h : Par X i j) : dep X j = dep X i + 1 := by
  obtain ⟨⟨l, a⟩, b⟩ := h
  have low : ∀ m, m ≤ j → i + 1 ≤ m → (∀ u, m ≤ u → u ≤ j → dep X j ≤ dep X u) → dep X j ≤ dep X (i+1) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro h h' w
      rcases Nat.eq_or_lt_of_le h' with e | e
      · exact w _ (by omega) (by omega)
      · refine ih (by omega) (by omega) fun u v v' => ?_
        rcases Nat.eq_or_lt_of_le v with rfl | v
        · by_contra c
          exact b m (by omega) (by omega) ⟨by omega, fun t x y => by have := w t (by omega) y; omega⟩
        · exact w u (by omega) v'
  have := low j le_rfl l fun u x y => by rw [Nat.le_antisymm y x]
  have := st i (by omega)
  have := a j l le_rfl
  omega

/-- **Maps of positions are maps of forests**, for tapes with one root n. -/
theorem map_iff {C C' : Frt} : (∃ f, IsMap (fl 0 (.cons .n C .nil)) (fl 0 (.cons .n C' .nil)) f) ↔ Inc true (.cons .n C .nil) (.cons .n C' .nil) := by
  constructor
  · rintro ⟨f, h⟩
    refine inc_of_lm (d := 0) (e := 0) (f := f) ⟨h.bd, h.lt, h.lb, h.sec, fun i j l m u v w => ?_, fun i l u w => ?_⟩
    · exact dep_of (step_fl _ _) (h.bd j m) (h.par i j l m u (par_of v w))
    · rcases i with _ | i
      · cases u
      · have := ge_fl 1 C i (by simpa [fl] using l)
        rw [show fl 0 (.cons .n C .nil) = (0, .n) :: fl 1 C by simp [fl]] at w
        have w : dep (fl 1 C) i = 0 := w
        omega
  · intro h
    obtain ⟨f, h⟩ := lm_of_inc h 0 0
    exact ⟨f, h.bd, h.lt, h.lb, h.sec, fun i j l m u v => par_of ((h.sec i j l m).mp v.1) (h.par i j l m u v.1 (dep_of (step_fl _ _) m v))⟩

end LogicUnity.CrossRepo.MixedRows
