import LogicUnity.CrossRepo.RoadFootRowAll

/-!
# The values of words and Buchholz's terms

`RoadFootRowAll` gives each word a value: a row of children, contents of a point of kind `j` having only children of kind at most `j + 1`, and the condition
`N j` looks at contents of points of kind `j` only. Buchholz's terms: a row of children `D_k a`, falling, `D_k a` normal if all of `G_k a` is below `a`, where
`G_k` collects the contents of all points of kind `≥ k` reached through such points (`Gb`), and no bound on the kinds.

`ph j` turns a value on level `j` into a term: if the row begins with a point of kind `j + 1` whose contents have children of kind `≥ j + 2`, these children are
put in front (and the point itself is dropped if there is nothing else in it).

`ph_lt`: `ph j` keeps the order. `ph_b`: the image is normal in Buchholz's sense. `ph_onto`: each normal term is reached.
-/

namespace LogicUnity.CrossRepo.RoadFootTermMap
open RoadFootRowOrder (T Ch ch ch_lt Mem nil_le not_lt_nil sz)
open RoadFootRowOrder.T
open RoadFootRowAll (Gp Nd N Nc n_part nd_mem)

/-! ## Rows -/
def ap : T → T → T | nil, B => B | cons k X R, B => cons k X (ap R B)
/-- The children from the left as long as the kind is at least `i`, and the rest. -/
def big (i : ℕ) : T → T | nil => nil | cons k X R => if i ≤ k then cons k X (big i R) else nil
def low (i : ℕ) : T → T | nil => nil | cons k X R => if i ≤ k then low i R else cons k X R
def Kh (i : ℕ) : T → Prop | nil => True | cons k _ _ => k < i
def Ka (i : ℕ) : T → Prop | nil => True | cons k _ R => i ≤ k ∧ Ka i R
/-- All kinds are at most `j + 1`. -/
def Kl (j : ℕ) (x : T) : Prop := ∀ k X, Mem (ch k X) x → k ≤ j + 1
/-- Falling. -/
def Fa : T → Prop | nil => True | cons k X R => (∀ k' X', Mem (ch k' X') R → k' < k ∨ k' = k ∧ X' ≤ X) ∧ Fa R

theorem cons_lt {k X R k' X' R'} : cons k X R < cons k' X' R' ↔ k < k' ∨ k = k' ∧ (X < X' ∨ X = X' ∧ R < R') := Iff.rfl
theorem nil_lt' (k X R) : nil < cons k X R := trivial
theorem mem_cons {c k X R} : Mem c (cons k X R) ↔ c = ch k X ∨ Mem c R := Iff.rfl
theorem mem_cons' {k' X' k X R} : Mem (ch k' X') (cons k X R) ↔ (k' = k ∧ X' = X) ∨ Mem (ch k' X') R := by
  rw [mem_cons, toLex_inj, Prod.mk.injEq]
theorem ap_big_low (i) : ∀ x, ap (big i x) (low i x) = x
  | nil => rfl
  | cons _ _ R => by
    unfold big low; split_ifs
    · simp only [ap, ap_big_low i R]
    · rfl
theorem ap_nil : ∀ x, ap x nil = x
  | nil => rfl
  | cons k X R => by simp only [ap, ap_nil R]
theorem ka_big (i) : ∀ x, Ka i (big i x)
  | nil => trivial
  | cons k X R => by
    unfold big; split_ifs with h
    · exact ⟨h, ka_big i R⟩
    · trivial
theorem kh_low (i) : ∀ x, Kh i (low i x)
  | nil => trivial
  | cons k X R => by
    unfold low; split_ifs with h
    · exact kh_low i R
    · exact not_le.1 h
theorem mem_ap {c B} : ∀ {A}, Mem c (ap A B) ↔ Mem c A ∨ Mem c B
  | nil => ⟨.inr, fun h => h.elim False.elim id⟩
  | cons k X R => by simp only [ap, mem_cons, mem_ap (A := R), or_assoc]
theorem mem_big {c i x} (h : Mem c (big i x)) : Mem c x := by rw [← ap_big_low i x]; exact mem_ap.2 (.inl h)
theorem mem_low {c i x} (h : Mem c (low i x)) : Mem c x := by rw [← ap_big_low i x]; exact mem_ap.2 (.inr h)
theorem ka_mem {i} : ∀ {x k X}, Ka i x → Mem (ch k X) x → i ≤ k
  | nil, _, _, _, h => h.elim
  | cons k X R, _, _, h, m => (mem_cons'.1 m).elim (fun e => e.1 ▸ h.1) fun m => ka_mem h.2 m
theorem fa_low {i} : ∀ {x}, Fa x → Fa (low i x)
  | nil, _ => trivial
  | cons k X R, h => by
    unfold low; split_ifs
    · exact fa_low h.2
    · exact h
theorem kl_low {j x} (h : Fa x) : Kl j (low (j + 2) x) := by
  have a := kh_low (j + 2) x
  have b := fa_low (i := j + 2) h
  revert a b
  cases low (j + 2) x with
  | nil => exact fun _ _ _ _ h => h.elim
  | cons k X R =>
    intro a b k' X' m
    have a : k < j + 2 := a
    rcases mem_cons'.1 m with m | m
    · omega
    · have := b.1 k' X' m; omega
theorem kl_kh {j x} (h : Kl j x) : Kh (j + 2) x := by
  cases x with
  | nil => trivial
  | cons k X R => have := h k X (.inl rfl); change k < j + 2; omega
theorem kl_tail {j k X R} (h : Kl j (cons k X R)) : Kl j R := fun k X m => h k X (.inr m)
theorem big_eq {i A B} : Ka i A → Kh i B → big i (ap A B) = A := by
  induction A with
  | nil =>
    intro _ h
    cases B with
    | nil => rfl
    | cons k X R => exact if_neg (not_le.2 h)
  | cons k X R _ ih => intro h h'; simp only [ap, big, if_pos h.1, ih h.2 h']
theorem big_big (i x) : big i (big i x) = big i x := by
  have := big_eq (B := nil) (ka_big i x) trivial
  rwa [ap_nil] at this
theorem big_mono {i} : ∀ {x y}, x < y → big i x ≤ big i y
  | _, nil, h => absurd h (not_lt_nil _)
  | nil, cons _ _ _, _ => nil_le _
  | cons k X R, cons k' X' R', h => by
    unfold big
    split_ifs with a b b
    · rcases cons_lt.1 h with h | ⟨h, h' | ⟨h', h2⟩⟩
      · exact le_of_lt (cons_lt.2 (.inl h))
      · exact le_of_lt (cons_lt.2 (.inr ⟨h, .inl h'⟩))
      · subst h h'
        rcases (big_mono (i := i) h2).eq_or_lt with e | e
        · rw [e]
        · exact le_of_lt (cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, e⟩⟩))
    · rcases cons_lt.1 h with h | h <;> omega
    · exact nil_le _
    · exact le_rfl
theorem big_le (i x) : big i x ≤ x := by
  induction x with
  | nil => exact le_rfl
  | cons k X R _ ih =>
    unfold big; split_ifs
    · rcases ih.eq_or_lt with e | e
      · rw [e]
      · exact le_of_lt (cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, e⟩⟩))
    · exact nil_le _
theorem ap_lt {A B} (h : A < B) : ∀ M, ap M A < ap M B
  | nil => h
  | cons _ _ R => cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, ap_lt h R⟩⟩)
theorem le_ap (M B) : M ≤ ap M B := by
  cases B with
  | nil => rw [ap_nil]
  | cons k X R => have := ap_lt (nil_lt' k X R) M; rw [ap_nil] at this; exact this.le
theorem lt_ap (M) {B} (h : B ≠ nil) : M < ap M B := by
  cases B with
  | nil => exact absurd rfl h
  | cons k X R => have := ap_lt (nil_lt' k X R) M; rwa [ap_nil] at this
theorem ap_lt_big {i A B} (hA : Kh i A) : ∀ {M M'}, M < M' → Ka i M' → ap M A < ap M' B
  | _, nil, h, _ => absurd h (not_lt_nil _)
  | nil, cons k X R, _, h => by
    cases A with
    | nil => exact nil_lt' _ _ _
    | cons k' X' R' => have a : k' < i := hA; have := h.1; exact cons_lt.2 (.inl (by omega))
  | cons k X R, cons k' X' R', h, h' => by
    rcases cons_lt.1 h with h | ⟨h, g | ⟨g, h2⟩⟩
    · exact cons_lt.2 (.inl h)
    · exact cons_lt.2 (.inr ⟨h, .inl g⟩)
    · exact cons_lt.2 (.inr ⟨h, .inr ⟨g, ap_lt_big hA h2 h'.2⟩⟩)
/-- Between `M` and `M` with something behind there are only rows that begin with `M`. -/
theorem between {L} : ∀ {M y}, M ≤ y → y < ap M L → ∃ l, y = ap M l ∧ l < L
  | nil, y, _, h => ⟨y, rfl, h⟩
  | cons k X R, nil, h, _ => absurd h (nil_lt' k X R).not_ge
  | cons k X R, cons k' X' R', h, h0 => by
    have h' := cons_lt.1 h0
    clear h0
    rcases h.eq_or_lt with e | e
    · cases e
      have : R < ap R L := by
        rcases h' with h' | ⟨_, h' | ⟨_, h'⟩⟩
        exacts [absurd h' (lt_irrefl _), absurd h' (lt_irrefl _), h']
      obtain ⟨l, a, b⟩ := between le_rfl this
      exact ⟨l, congrArg (cons k X) a, b⟩
    · clear h
      replace e := cons_lt.1 e
      rcases e with e | ⟨rfl, e | ⟨rfl, e⟩⟩
      · rcases h' with h' | h' <;> omega
      · rcases h' with h' | ⟨_, h' | ⟨h', _⟩⟩
        exacts [absurd h' (lt_irrefl _), absurd (e.trans h') (lt_irrefl _), absurd (h' ▸ e) (lt_irrefl _)]
      · rcases h' with h' | ⟨_, h' | ⟨_, h'⟩⟩
        · exact absurd h' (lt_irrefl _)
        · exact absurd h' (lt_irrefl _)
        · obtain ⟨l, a, b⟩ := between e.le h'
          exact ⟨l, congrArg (cons k X) a, b⟩

/-! ## The head of a row on level `j` -/
open Classical in
noncomputable def fx (j : ℕ) : T → T
  | nil => nil
  | cons k z R => if k = j + 1 then (if z ≠ nil ∧ big (j + 2) z = z then ap z R else ap (big (j + 2) z) (cons k z R)) else cons k z R
theorem fx_ne {j k z R} (h : k ≠ j + 1) : fx j (cons k z R) = cons k z R := if_neg h
theorem fx_full {j z R} (h : z ≠ nil) (h' : big (j + 2) z = z) : fx j (cons (j + 1) z R) = ap z R :=
  (if_pos rfl).trans (if_pos ⟨h, h'⟩)
theorem fx_keep {j z R} (h : ¬ (z ≠ nil ∧ big (j + 2) z = z)) : fx j (cons (j + 1) z R) = ap (big (j + 2) z) (cons (j + 1) z R) :=
  (if_pos rfl).trans (if_neg h)
theorem tail_lt {k X X' R B} (h : ∀ k' X', Mem (ch k' X') R → k' < k ∨ k' = k ∧ X' ≤ X) (l : X < X') : R < cons k X' B := by
  cases R with
  | nil => exact nil_lt' _ _ _
  | cons k' Y R' => exact cons_lt.2 ((h k' Y (.inl rfl)).imp id fun h => ⟨h.1, .inl (h.2.trans_lt l)⟩)
theorem fx_lt {j x y} (fx' : Fa x) (kx : Kl j x) (ky : Kl j y) (h : x < y) : fx j x < fx j y := by
  cases y with
  | nil => exact absurd h (not_lt_nil _)
  | cons k' z' R' =>
    have k1 := ky k' z' (.inl rfl)
    cases x with
    | nil =>
      change nil < _
      by_cases a : k' = j + 1
      · subst a
        by_cases b : z' ≠ nil ∧ big (j + 2) z' = z'
        · rw [fx_full b.1 b.2]
          cases z' with
          | nil => exact absurd rfl b.1
          | cons _ _ _ => exact nil_lt' _ _ _
        · rw [fx_keep b]
          cases big (j + 2) z' <;> exact nil_lt' _ _ _
      · rw [fx_ne a]; exact h
    | cons k z R =>
      have k0 := kx k z (.inl rfl)
      have hh : ∀ X, Kh (j + 2) (cons (j + 1) X R') := fun _ => Nat.lt_succ_self _
      replace h := cons_lt.1 h
      rcases h with h | ⟨rfl, h⟩
      · rw [fx_ne (show k ≠ j + 1 by omega)]
        by_cases a : k' = j + 1
        · subst a
          by_cases b : z' ≠ nil ∧ big (j + 2) z' = z'
          · rw [fx_full b.1 b.2]
            have c := ka_big (j + 2) z'
            rw [b.2] at c
            cases z' with
            | nil => exact absurd rfl b.1
            | cons k2 _ _ => have := c.1; exact cons_lt.2 (.inl (by omega))
          · rw [fx_keep b]
            have c := ka_big (j + 2) z'
            revert c
            cases big (j + 2) z' with
            | nil => exact fun _ => cons_lt.2 (.inl h)
            | cons k2 _ _ => intro c; have := c.1; exact cons_lt.2 (.inl (by omega))
        · rw [fx_ne a]; exact cons_lt.2 (.inl h)
      · by_cases a : k = j + 1
        · subst a
          rcases h with h | ⟨rfl, h⟩
          · have bm := big_mono (i := j + 2) h
            by_cases b : z ≠ nil ∧ big (j + 2) z = z <;> by_cases b' : z' ≠ nil ∧ big (j + 2) z' = z'
            · rw [fx_full b.1 b.2, fx_full b'.1 b'.2]
              exact ap_lt_big (kl_kh (kl_tail kx)) h (b'.2 ▸ ka_big _ _)
            · rw [fx_full b.1 b.2, fx_keep b']
              rw [b.2] at bm
              rcases bm.eq_or_lt with e | e
              · rw [← e]; exact ap_lt (tail_lt fx'.1 h) _
              · exact ap_lt_big (kl_kh (kl_tail kx)) e (ka_big _ _)
            · rw [fx_keep b, fx_full b'.1 b'.2]
              exact ap_lt_big (kl_kh kx) ((big_le _ _).trans_lt h) (b'.2 ▸ ka_big _ _)
            · rw [fx_keep b, fx_keep b']
              rcases bm.eq_or_lt with e | e
              · rw [← e]; exact ap_lt (cons_lt.2 (.inr ⟨rfl, .inl h⟩)) _
              · exact ap_lt_big (kl_kh kx) e (ka_big _ _)
          · by_cases b : z ≠ nil ∧ big (j + 2) z = z
            · rw [fx_full b.1 b.2, fx_full b.1 b.2]; exact ap_lt h _
            · rw [fx_keep b, fx_keep b]; exact ap_lt (cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)) _
        · rw [fx_ne a, fx_ne a]; exact cons_lt.2 (.inr ⟨rfl, h⟩)

/-! ## The map -/
noncomputable def mp : T → T | nil => nil | cons k X R => cons k (fx k (mp X)) (mp R)
noncomputable def ph (j : ℕ) (X : T) : T := fx j (mp X)
theorem mem_mp {k y} : ∀ {X}, Mem (ch k y) (mp X) ↔ ∃ Y, Mem (ch k Y) X ∧ y = ph k Y
  | nil => ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  | cons k' X R => by
    rw [mp, mem_cons', mem_mp]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨Y, h, e⟩)
      exacts [⟨X, .inl rfl, rfl⟩, ⟨Y, .inr h, e⟩]
    · rintro ⟨Y, h, e⟩
      rcases mem_cons'.1 h with ⟨rfl, rfl⟩ | h
      exacts [.inl ⟨rfl, e⟩, .inr ⟨Y, h, e⟩]
/-- Kinds: contents of a point of kind `k` have children of kind at most `k + 1`, at all depths. -/
def Kr : T → Prop | nil => True | cons k X R => ((∀ k' X', Mem (ch k' X') X → k' ≤ k + 1) ∧ Kr X) ∧ Kr R
def Kc (j : ℕ) (X : T) : Prop := Kl j X ∧ Kr X
theorem kr_mem {k X} : ∀ {R}, Kr R → Mem (ch k X) R → Kc k X
  | nil, _, h => h.elim
  | cons _ _ _, h, m => by
    rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
    exacts [h.1, kr_mem h.2 m]
theorem sz_mem {k X} : ∀ {R}, Mem (ch k X) R → sz X < sz R
  | nil, h => h.elim
  | cons _ _ _, m => by
    rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
    · simp only [sz]; omega
    · have := sz_mem m; simp only [sz]; omega
theorem kl_mp {j X} (h : Kl j X) : Kl j (mp X) := fun k _ m => by
  obtain ⟨Y, a, _⟩ := mem_mp.1 m
  exact h k Y a
/-- The order is kept up to a size. -/
def Mo (n : ℕ) : Prop := ∀ X Y, sz X + sz Y ≤ n → Nd X → Kr X → Nd Y → Kr Y → X < Y → mp X < mp Y
theorem le_ch {k X k' X'} : ch k' X' ≤ ch k X ↔ k' < k ∨ k' = k ∧ X' ≤ X := Prod.Lex.le_iff
theorem fa_mp {n} (H : Mo n) : ∀ m X, sz X ≤ m → sz X ≤ n + 1 → Nd X → Kr X → Fa (mp X) := by
  intro m
  induction m with
  | zero =>
    intro X h
    cases X with
    | nil => exact fun _ _ _ => trivial
    | cons _ _ _ => simp [sz] at h
  | succ m ih =>
    intro X
    cases X with
    | nil => exact fun _ _ _ _ => trivial
    | cons k X R =>
      intro h h' hn hk
      simp only [sz] at h h'
      refine ⟨fun k' y m => ?_, ih R (by omega) (by omega) hn.2.2 hk.2⟩
      obtain ⟨Y, a, rfl⟩ := mem_mp.1 m
      have s := sz_mem a
      refine (le_ch.1 (hn.2.1 _ a)).imp id fun ⟨e, l⟩ => ⟨e, ?_⟩
      subst e
      rcases l.eq_or_lt with rfl | l
      · exact le_rfl
      · have nY : Nd Y := (nd_mem hn.2.2 a).1
        have kY := kr_mem hk.2 a
        exact (fx_lt (ih Y (by omega) (by omega) nY kY.2) (kl_mp kY.1) (kl_mp hk.1.1)
          (H Y X (by omega) nY kY.2 hn.1.1 hk.1.2 l)).le
theorem mo : ∀ n, Mo n := by
  intro n
  induction n with
  | zero =>
    intro X Y h _ _ _ _ l
    cases Y with
    | nil => exact absurd l (not_lt_nil _)
    | cons _ _ _ => simp [sz] at h
  | succ n ih =>
    intro X Y h nX kX nY kY l
    cases Y with
    | nil => exact absurd l (not_lt_nil _)
    | cons k' X' R' =>
      cases X with
      | nil => exact nil_lt' _ _ _
      | cons k X R =>
        simp only [sz] at h
        replace l := cons_lt.1 l
        rcases l with l | ⟨rfl, l | ⟨rfl, l⟩⟩
        · exact cons_lt.2 (.inl l)
        · exact cons_lt.2 (.inr ⟨rfl, .inl (fx_lt (fa_mp ih _ X le_rfl (by omega) nX.1.1 kX.1.2) (kl_mp kX.1.1) (kl_mp kY.1.1)
            (ih X X' (by omega) nX.1.1 kX.1.2 nY.1.1 kY.1.2 l))⟩)
        · exact cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, ih R R' (by omega) nX.2.2 kX.2 nY.2.2 kY.2 l⟩⟩)
/-- Values on level `j`: normal (`N j`), with the bound on the kinds. -/
def C (j : ℕ) (X : T) : Prop := N j X ∧ Kc j X
theorem falling {X} (h : Nd X) (h' : Kr X) : Fa (mp X) := fa_mp (mo (sz X)) _ X le_rfl (by omega) h h'
theorem ph_lt' {j X Y} (h : Nd X) (h' : Kc j X) (g : Nd Y) (g' : Kc j Y) (l : X < Y) : ph j X < ph j Y :=
  fx_lt (falling h h'.2) (kl_mp h'.1) (kl_mp g'.1) (mo _ X Y le_rfl h h'.2 g g'.2 l)
theorem ph_iff' {j X Y} (h : Nd X) (h' : Kc j X) (g : Nd Y) (g' : Kc j Y) : ph j X < ph j Y ↔ X < Y := by
  refine ⟨fun l => ?_, ph_lt' h h' g g'⟩
  by_contra c
  rcases (not_lt.1 c).eq_or_lt with rfl | c
  exacts [lt_irrefl _ l, lt_irrefl _ (l.trans (ph_lt' g g' h h' c))]
theorem ph_iff {j X Y} (h : C j X) (g : C j Y) : ph j X < ph j Y ↔ X < Y := ph_iff' h.1.1 h.2 g.1.1 g.2

/-! ## The contents of points of kind `j` seen on level `j` -/
theorem gp_ap {j y B} : ∀ {A}, Gp j y (ap A B) ↔ Gp j y A ∨ Gp j y B
  | nil => ⟨.inr, fun h => h.elim False.elim id⟩
  | cons k X R => by simp only [ap, Gp, gp_ap (A := R), or_assoc]
theorem gp_big {j y i x} (h : Gp j y (big i x)) : Gp j y x := by rw [← ap_big_low i x]; exact gp_ap.2 (.inl h)
theorem gp_fx {j i y} (h : j ≤ i) (x) : Gp j y (fx i x) ↔ Gp j y x := by
  cases x with
  | nil => exact Iff.rfl
  | cons k z R =>
    by_cases a : k = i + 1
    · subst a
      have e : Gp j y (cons (i + 1) z R) ↔ Gp j y z ∨ Gp j y R := by
        have h1 : i + 1 ≠ j := by omega
        have h2 : j < i + 1 := by omega
        simp only [Gp, h1, h2, false_and, true_and, false_or]
      by_cases b : z ≠ nil ∧ big (i + 2) z = z
      · rw [fx_full b.1 b.2, e, gp_ap]
      · rw [fx_keep b, gp_ap]
        exact ⟨fun c => c.elim (fun c => e.2 (.inl (gp_big c))) id, .inr⟩
    · rw [fx_ne a]
theorem gp_mp {j y} : ∀ {X}, Gp j y (mp X) ↔ ∃ Y, Gp j Y X ∧ y = ph j Y
  | nil => ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  | cons k X R => by
    have e : j < k → (Gp j y (fx k (mp X)) ↔ ∃ Y, Gp j Y X ∧ y = ph j Y) := fun h => by rw [gp_fx h.le, gp_mp]
    simp only [mp, Gp, gp_mp (X := R)]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨h, g⟩) | ⟨Y, h, r⟩)
      · exact ⟨X, .inl (.inl ⟨rfl, rfl⟩), rfl⟩
      · obtain ⟨Y, a, b⟩ := (e h).1 g; exact ⟨Y, .inl (.inr ⟨h, a⟩), b⟩
      · exact ⟨Y, .inr h, r⟩
    · rintro ⟨Y, (⟨rfl, rfl⟩ | ⟨h, g⟩) | h, r⟩
      · exact .inl (.inl ⟨rfl, r⟩)
      · exact .inl (.inr ⟨h, (e h).2 ⟨Y, g, r⟩⟩)
      · exact .inr ⟨Y, h, r⟩
theorem gp_ph {j y X} : Gp j y (ph j X) ↔ ∃ Y, Gp j Y X ∧ y = ph j Y := (gp_fx le_rfl _).trans gp_mp
theorem kc_part {j x} : ∀ {V}, Kr V → Gp j x V → Kc j x
  | nil, _, h => h.elim
  | cons k X R, hn, h => by
    rcases h with (⟨rfl, rfl⟩ | ⟨_, h⟩) | h
    exacts [hn.1, kc_part hn.1.2 h, kc_part hn.2 h]

/-! ## Buchholz's terms -/
/-- `x ∈ G_j t`: the contents of the points of kind at least `j` that are reached through such points. -/
def Gb (j : ℕ) (x : T) : T → Prop | nil => False | cons k X R => j ≤ k ∧ (x = X ∨ Gb j x X) ∨ Gb j x R
/-- Normal terms: sums of `D_k a`, falling, each `a` normal with all of `G_k a` below `a`. -/
def Nb : T → Prop
  | nil => True
  | cons k X R => (Nb X ∧ ∀ x, Gb k x X → x < X) ∧ (∀ k' X', Mem (ch k' X') R → k' < k ∨ k' = k ∧ X' ≤ X) ∧ Nb R
/-- `D_j t` is a normal term. -/
def B (j : ℕ) (t : T) : Prop := Nb t ∧ ∀ x, Gb j x t → x < t
theorem nb_fa : ∀ {t}, Nb t → Fa t
  | nil, _ => trivial
  | cons _ _ _, h => ⟨h.2.1, nb_fa h.2.2⟩
theorem nb_mem {k X} : ∀ {R}, Nb R → Mem (ch k X) R → B k X
  | nil, _, h => h.elim
  | cons _ _ _, h, m => by
    rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
    exacts [h.1, nb_mem h.2.2 m]
theorem nb_iff : ∀ {t}, Nb t ↔ Fa t ∧ ∀ k X, Mem (ch k X) t → B k X
  | nil => ⟨fun _ => ⟨trivial, fun _ _ h => h.elim⟩, fun _ => trivial⟩
  | cons k X R => ⟨fun h => ⟨nb_fa h, fun _ _ m => nb_mem h m⟩, fun ⟨h, h'⟩ =>
      ⟨h' k X (.inl rfl), h.1, nb_iff.2 ⟨h.2, fun k X m => h' k X (.inr m)⟩⟩⟩
theorem fa_ap {B} : ∀ {A}, Fa A → Fa B → (∀ k X k' X', Mem (ch k X) A → Mem (ch k' X') B → k' < k ∨ k' = k ∧ X' ≤ X) → Fa (ap A B)
  | nil, _, h, _ => h
  | cons k X R, h, h', g => ⟨fun k' X' m => (mem_ap.1 m).elim (h.1 k' X') (g k X k' X' (.inl rfl)),
      fa_ap h.2 h' fun k X k' X' m => g k X k' X' (.inr m)⟩
theorem fa_big {i} : ∀ {x}, Fa x → Fa (big i x)
  | nil, _ => trivial
  | cons k X R, h => by
    unfold big; split_ifs
    · exact ⟨fun k' X' m => h.1 k' X' (mem_big m), fa_big h.2⟩
    · trivial
theorem gb_mem {j x k X} (h : j ≤ k) (h' : x = X ∨ Gb j x X) : ∀ {t}, Mem (ch k X) t → Gb j x t
  | nil, m => m.elim
  | cons _ _ _, m => by
    rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
    exacts [.inl ⟨h, h'⟩, .inr (gb_mem h h' m)]
theorem gp_gb {i k z} (h : k ≤ i) : ∀ {X}, Gp i z X → Gb k z X
  | nil, h => h.elim
  | cons a X R, g => by
    rcases g with (⟨rfl, rfl⟩ | ⟨h', g⟩) | g
    exacts [.inl ⟨h, .inl rfl⟩, .inl ⟨by omega, .inr (gp_gb h g)⟩, .inr (gp_gb h g)]
theorem gb_down {j k x} (h : j ≤ k) : ∀ {t}, Gb k x t → Gb j x t
  | nil, h => h.elim
  | cons a X R, g => by
    rcases g with ⟨h', rfl | g⟩ | g
    exacts [.inl ⟨by omega, .inl rfl⟩, .inl ⟨by omega, .inr (gb_down h g)⟩, .inr (gb_down h g)]
theorem gb_ap {j y B} : ∀ {A}, Gb j y (ap A B) ↔ Gb j y A ∨ Gb j y B
  | nil => ⟨.inr, fun h => h.elim False.elim id⟩
  | cons k X R => by simp only [ap, Gb, gb_ap (A := R), or_assoc]
theorem gb_sz {j x} : ∀ {t}, Gb j x t → sz x < sz t
  | nil, h => h.elim
  | cons a X R, g => by
    simp only [sz]
    rcases g with ⟨_, rfl | g⟩ | g
    · omega
    · have := gb_sz g; omega
    · have := gb_sz g; omega
/-- For `G_j t < u` it is enough to look at points of kind `k ≥ j` that are reached through greater kinds than `k`. -/
theorem gb_of {u} : ∀ {t j}, Nb t → (∀ k, j ≤ k → ∀ y, Gp k y t → y < u) → ∀ y, Gb j y t → y < u
  | nil, _, _, _ => fun _ h => h.elim
  | cons k X R, j, hn, h => by
    intro y hy
    rcases hy with ⟨l, hy⟩ | hy
    · have hX : X < u := h k l X (.inl (.inl ⟨rfl, rfl⟩))
      rcases hy with rfl | hy
      · exact hX
      · refine gb_of hn.1.1 (fun i hi z hz => ?_) y hy
        rcases Nat.lt_or_ge i k with q | q
        · exact h i hi z (.inl (.inr ⟨q, hz⟩))
        · exact (hn.1.2 z (gp_gb q hz)).trans hX
    · exact gb_of hn.2.2 (fun i hi z hz => h i hi z (.inr hz)) y hy
theorem gp_child {k y} : ∀ {t}, Gp k y t → ∃ i X, Mem (ch i X) t ∧ (i = k ∧ y = X ∨ k < i ∧ Gp k y X)
  | nil, h => h.elim
  | cons i X R, h => by
    rcases h with h | h
    · exact ⟨i, X, .inl rfl, h⟩
    · obtain ⟨i, X, m, h⟩ := gp_child h; exact ⟨i, X, .inr m, h⟩
theorem b_low_lt {j z R} (hz : B (j + 1) z) : low (j + 2) z < cons (j + 1) z R := by
  have a := kh_low (j + 2) z
  have b : ∀ k X, Mem (ch k X) (low (j + 2) z) → Mem (ch k X) z := fun _ _ => mem_low
  revert a b
  cases low (j + 2) z with
  | nil => exact fun _ _ => nil_lt' _ _ _
  | cons k X R' =>
    intro a b
    have a : k < j + 2 := a
    rcases Nat.lt_or_ge k (j + 1) with q | q
    · exact cons_lt.2 (.inl q)
    · have q : k = j + 1 := by omega
      exact cons_lt.2 (.inr ⟨q, .inl (hz.2 X (gb_mem q.ge (.inl rfl) (b k X (.inl rfl))))⟩)
/-- The head of a normal row on level `j` gives a normal term, if the contents of the points of kind `j` seen are smaller. -/
theorem b_fx {j x} (hn : Nb x) (hk : Kl j x) (h : ∀ y, Gp j y (fx j x) → y < fx j x) : B j (fx j x) := by
  suffices H : Nb (fx j x) ∧ ∀ k, j < k → ∀ y, Gp k y (fx j x) → y < fx j x from
    ⟨H.1, gb_of H.1 fun k q y g => q.eq_or_lt.elim (fun e => h y (e ▸ g)) fun q => H.2 k q y g⟩
  clear h
  cases x with
  | nil => exact ⟨trivial, fun _ _ _ h => h.elim⟩
  | cons a z R =>
    have ha := hk a z (.inl rfl)
    by_cases e : a = j + 1
    · subst e
      have hz : B (j + 1) z := hn.1
      have child : ∀ {k y}, j < k → Gp k y (cons (j + 1) z R) → k = j + 1 ∧ (y = z ∨ y ≤ z ∧ R ≠ nil) := by
        intro k y q g
        obtain ⟨i, X, m, g⟩ := gp_child g
        have := hk i X m
        rcases g with ⟨rfl, rfl⟩ | ⟨g, _⟩
        · refine ⟨by omega, ?_⟩
          rcases mem_cons'.1 m with m | m
          · exact .inl m.2
          · refine .inr ⟨?_, by rintro rfl; exact m⟩
            rcases hn.2.1 _ _ m with c | c
            · omega
            · exact c.2
        · omega
      have cross : ∀ {S}, (∀ k X, Mem (ch k X) S → k ≤ j + 1) → ∀ k X k' X', Mem (ch k X) (big (j + 2) z) → Mem (ch k' X') S → k' < k ∨ k' = k ∧ X' ≤ X :=
        fun hS k X k' X' m m' => by
          have := ka_mem (ka_big _ _) m
          have := hS _ _ m'
          omega
      have nbig : ∀ k X, Mem (ch k X) (big (j + 2) z) → B k X := fun k X m => nb_mem hz.1 (mem_big m)
      by_cases b : z ≠ nil ∧ big (j + 2) z = z
      · rw [fx_full b.1 b.2]
        constructor
        · refine nb_iff.2 ⟨fa_ap (nb_fa hz.1) (nb_fa hn.2.2) (by have := cross (kl_tail hk); rwa [b.2] at this), fun k X m => ?_⟩
          exact (mem_ap.1 m).elim (nb_mem hz.1) (nb_mem hn.2.2)
        · intro k q y g
          rcases gp_ap.1 g with g | g
          · exact (hz.2 y (gp_gb q g)).trans_le (le_ap _ _)
          · have hR : R ≠ nil := by rintro rfl; exact g
            have := (child q (.inr g)).2
            exact (this.elim le_of_eq And.left).trans_lt (lt_ap z hR)
      · rw [fx_keep b]
        have zl : z < ap (big (j + 2) z) (cons (j + 1) z R) := by
          conv_lhs => rw [← ap_big_low (j + 2) z]
          exact ap_lt (b_low_lt hz) _
        constructor
        · exact nb_iff.2 ⟨fa_ap (fa_big (nb_fa hz.1)) (nb_fa hn) (cross hk), fun k X m => (mem_ap.1 m).elim (nbig k X) (nb_mem hn)⟩
        · intro k q y g
          rcases gp_ap.1 g with g | g
          · exact (hz.2 y (gp_gb q (gp_big g))).trans zl
          · exact ((child q g).2.elim le_of_eq And.left).trans_lt zl
    · rw [fx_ne e]
      refine ⟨hn, fun k q y g => ?_⟩
      exfalso
      obtain ⟨i, X, m, g⟩ := gp_child g
      have : i ≤ a := by
        rcases mem_cons'.1 m with m | m
        · exact m.1.le
        · have := hn.2.1 _ _ m; omega
      omega
/-- **The image is normal in Buchholz's sense.** -/
theorem ph_b : ∀ n j X, sz X ≤ n → C j X → B j (ph j X) := by
  intro n
  induction n with
  | zero =>
    intro j X h _
    cases X with
    | nil => exact ⟨trivial, fun _ h => h.elim⟩
    | cons _ _ _ => simp [sz] at h
  | succ n ih =>
    intro j X h hX
    have nb : Nb (mp X) := nb_iff.2 ⟨falling hX.1.1 hX.2.2, fun k y m => by
      obtain ⟨Y, a, rfl⟩ := mem_mp.1 m
      have := sz_mem a
      exact ih k Y (by omega) ⟨nd_mem hX.1.1 a, kr_mem hX.2.2 a⟩⟩
    refine b_fx nb (kl_mp hX.2.1) fun y g => ?_
    obtain ⟨Y, a, rfl⟩ := gp_ph.1 g
    exact (ph_iff ⟨n_part hX.1.1 a, kc_part hX.2.2 a⟩ hX).2 (hX.1.2 Y a)

/-! ## Each normal term is reached -/
/-- The head backwards. -/
theorem un {j t} (h : B j t) : ∃ x, fx j x = t ∧ Nb x ∧ Kl j x ∧ ∀ k X, Mem (ch k X) x → sz X < sz t ∨ k = j + 1 ∧ X = big (j + 2) t := by
  have e := ap_big_low (j + 2) t
  have kL := kl_low (j := j) (nb_fa h.1)
  have hL : Nb (low (j + 2) t) := nb_iff.2 ⟨fa_low (nb_fa h.1), fun k X m => nb_mem h.1 (mem_low m)⟩
  have cL : ∀ k X, Mem (ch k X) (low (j + 2) t) → sz X < sz t := fun k X m => sz_mem (mem_low m)
  by_cases hM : big (j + 2) t = nil
  · rw [hM] at e
    have e : low (j + 2) t = t := e
    refine ⟨t, ?_, h.1, e ▸ kL, fun k X m => .inl (sz_mem m)⟩
    cases t with
    | nil => rfl
    | cons k z R =>
      by_cases a : k = j + 1
      · subst a
        have hz : z < cons (j + 1) z R := h.2 z (.inl ⟨by omega, .inl rfl⟩)
        have hb : big (j + 2) z = nil := by
          cases z with
          | nil => rfl
          | cons k' _ _ => exact if_neg (by rcases cons_lt.1 hz with c | c <;> omega)
        rw [fx_keep (fun c => c.1 (c.2 ▸ hb)), hb]; rfl
      · exact fx_ne a
  · have kM := ka_big (j + 2) t
    by_cases H : ∃ z R, low (j + 2) t = cons (j + 1) z R ∧ big (j + 2) z = big (j + 2) t ∧ z ≠ big (j + 2) t
    · obtain ⟨z, R, a, b, c⟩ := H
      refine ⟨low (j + 2) t, ?_, hL, kL, fun k X m => .inl (cL k X m)⟩
      rw [a, fx_keep (fun d => c (d.2.symm.trans b)), b, ← a, e]
    · refine ⟨cons (j + 1) (big (j + 2) t) (low (j + 2) t), ?_, ⟨⟨?_, ?_⟩, ?_, hL⟩, ?_, ?_⟩
      · rw [fx_full hM (big_big _ _), e]
      · exact nb_iff.2 ⟨fa_big (nb_fa h.1), fun k X m => nb_mem h.1 (mem_big m)⟩
      · intro y g
        by_contra c
        have l : y < t := h.2 y (by rw [← e]; exact gb_ap.2 (.inl (gb_down (by omega) g)))
        rw [← e] at l
        obtain ⟨l', rfl, _⟩ := between (not_lt.1 c) l
        exact lt_irrefl _ (gb_sz (gb_ap.2 (.inl g) : Gb (j + 1) _ (ap _ l')))
      · intro k z m
        have q := kL k z m
        rcases Nat.lt_or_ge k (j + 1) with q' | q'
        · exact .inl q'
        · have q : k = j + 1 := by omega
          refine .inr ⟨q, ?_⟩
          subst q
          suffices S : ∀ z', (∃ R, low (j + 2) t = cons (j + 1) z' R) → z' ≤ big (j + 2) t by
            revert m S hL kL
            cases low (j + 2) t with
            | nil => exact fun _ _ m => m.elim
            | cons k' z' R' =>
              intro kL hL m S
              rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
              · exact S z ⟨R', rfl⟩
              · have := kL k' z' (.inl rfl)
                rcases hL.2.1 _ _ m with c | ⟨rfl, c⟩
                · omega
                · exact c.trans (S z' ⟨R', rfl⟩)
          rintro z' ⟨R, a⟩
          by_contra c
          have l : z' < t := h.2 z' (gb_mem (k := j + 1) (by omega) (.inl rfl) (mem_low (i := j + 2) (by rw [a]; exact .inl rfl)))
          rw [← e] at l
          obtain ⟨l, r, s⟩ := between (not_le.1 c).le l
          refine H ⟨z', R, a, ?_, (not_le.1 c).ne'⟩
          rw [r]; refine big_eq kM ?_
          rw [a] at s
          cases l with
          | nil => trivial
          | cons k2 _ _ => change k2 < j + 2; rcases cons_lt.1 s with s | s <;> omega
      · intro k X m
        rcases mem_cons'.1 m with m | m
        · exact m.1.le
        · exact kL k X m
      · intro k X m
        exact (mem_cons'.1 m).elim .inr fun m => .inl (cL k X m)
theorem mp_onto : ∀ {x}, Nb x → (∀ k y, Mem (ch k y) x → ∃ Y, C k Y ∧ ph k Y = y) → ∃ X, mp X = x ∧ Nd X ∧ Kr X
  | nil, _, _ => ⟨nil, rfl, trivial, trivial⟩
  | cons k y R, h, h' => by
    obtain ⟨X, a, b, c⟩ := mp_onto h.2.2 fun k y m => h' k y (.inr m)
    obtain ⟨Y, d, rfl⟩ := h' k y (.inl rfl)
    refine ⟨cons k Y X, by rw [mp, a]; rfl, ⟨d.1, ?_, b⟩, d.2, c⟩
    intro f m
    obtain ⟨⟨k', Z⟩, rfl⟩ := toLex.surjective f
    refine le_ch.2 ((h.2.1 k' (ph k' Z) (a ▸ mem_mp.2 ⟨Z, m, rfl⟩)).imp id fun ⟨e, l⟩ => ⟨e, ?_⟩)
    subst e
    by_contra q
    exact absurd (ph_lt' d.1.1 d.2 (nd_mem b m).1 (kr_mem c m) (not_le.1 q)) l.not_gt
/-- **Each normal term is reached.** -/
theorem ph_onto : ∀ n j t, sz t ≤ n → B j t → ∃ X, C j X ∧ ph j X = t := by
  intro n
  induction n with
  | zero =>
    intro j t h _
    cases t with
    | nil => exact ⟨nil, ⟨⟨trivial, fun _ h => h.elim⟩, fun _ _ h => h.elim, trivial⟩, rfl⟩
    | cons _ _ _ => simp [sz] at h
  | succ n ih =>
    have key : ∀ d j t, sz t ≤ n + 1 → (∀ k X, Mem (ch k X) t → k < j + 2 + d) → B j t → ∃ X, C j X ∧ ph j X = t := by
      have step : ∀ j t, sz t ≤ n + 1 → B j t → (∃ Y, C (j + 1) Y ∧ ph (j + 1) Y = big (j + 2) t) ∨ big (j + 2) t = nil → ∃ X, C j X ∧ ph j X = t := by
        intro j t s h H
        obtain ⟨x, a, b, c, d⟩ := un h
        obtain ⟨X, rfl, e, f⟩ := mp_onto b fun k y m => by
          rcases d k y m with l | ⟨rfl, rfl⟩
          · exact ih k y (by omega) (nb_mem b m)
          · rcases H with H | H
            · exact H
            · rw [H]; exact ⟨nil, ⟨⟨trivial, fun _ h => h.elim⟩, fun _ _ h => h.elim, trivial⟩, rfl⟩
        have kX : Kc j X := ⟨fun k Y m => c k _ (mem_mp.2 ⟨Y, m, rfl⟩), f⟩
        refine ⟨X, ⟨⟨e, fun Y g => ?_⟩, kX⟩, a⟩
        have : ph j Y < ph j X := by
          change _ < fx j (mp X)
          rw [a]; refine h.2 _ (gp_gb le_rfl ?_)
          rw [← a]; exact gp_ph.2 ⟨Y, g, rfl⟩
        exact (ph_iff' (n_part e g).1 (kc_part f g) e kX).1 this
      intro d
      induction d with
      | zero =>
        intro j t s k h
        refine step j t s h (.inr ?_)
        cases t with
        | nil => rfl
        | cons k' _ _ => exact if_neg (not_le.2 (k k' _ (.inl rfl)))
      | succ d ihd =>
        intro j t s k h
        by_cases hM : big (j + 2) t = nil
        · exact step j t s h (.inr hM)
        refine step j t s h (.inl (ihd (j + 1) _ ?_ (fun k' X m => by have := k k' X (mem_big m); omega) ?_))
        · refine le_trans ?_ s
          conv_rhs => rw [← ap_big_low (j + 2) t]
          have : ∀ A B, sz A ≤ sz (ap A B) := by
            intro A B
            induction A with
            | nil => exact Nat.zero_le _
            | cons _ _ _ _ i => simp only [ap, sz]; omega
          exact this _ _
        · refine ⟨nb_iff.2 ⟨fa_big (nb_fa h.1), fun k X m => nb_mem h.1 (mem_big m)⟩, fun y g => ?_⟩
          by_contra c
          have l : y < t := h.2 y (by rw [← ap_big_low (j + 2) t]; exact gb_ap.2 (.inl (gb_down (by omega) g)))
          rw [← ap_big_low (j + 2) t] at l
          obtain ⟨l', rfl, _⟩ := between (not_lt.1 c) l
          exact lt_irrefl _ (gb_sz (gb_ap.2 (.inl g) : Gb (j + 1) _ (ap _ l')))
    intro j t s h
    have bd : ∀ t : T, ∃ m, ∀ k X, Mem (ch k X) t → k < m := by
      intro t
      induction t with
      | nil => exact ⟨0, fun _ _ h => h.elim⟩
      | cons k X R _ i =>
        obtain ⟨m, i⟩ := i
        refine ⟨m + k + 1, fun k' X' h => ?_⟩
        rcases mem_cons'.1 h with h | h
        · omega
        · have := i k' X' h; omega
    obtain ⟨m, hm⟩ := bd t
    exact key m j t s (fun k X h => by have := hm k X h; omega) h
end LogicUnity.CrossRepo.RoadFootTermMap
