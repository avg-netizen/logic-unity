import LogicUnity.CrossRepo.RoadFootRankNest
import LogicUnity.CrossRepo.RoadFootWords

/-!
# Which of two forests has the greater rank? Kinds 0 and 1, no bound on the reach

`T`: rows as terms, ordered child by child from the left (kind first, then contents, a beginning is smaller). `T.add V e`: the last children
of `V` that are smaller than `e` go away, then `e` comes behind. `v1`: normal contents of a point of kind 1. `v0`: normal contents of a
point of kind 0. `seen`: the greatest `v0` of a point of kind 0 in a row, reached through points of kind 1, and whether its first occurrence stands
at the very end.
-/

namespace LogicUnity.CrossRepo.RoadFootRowOrder
open RoadFootReachMono RoadFootReachEnds Relation Filter

/-! ## Terms -/
inductive T | nil | cons (k : ℕ) (X R : T)
namespace T
def Lt : T → T → Prop
  | _, nil => False
  | nil, cons _ _ _ => True
  | cons k X R, cons k' X' R' => k < k' ∨ k = k' ∧ (Lt X X' ∨ X = X' ∧ Lt R R')
theorem lt_irr : ∀ a, ¬ Lt a a
  | nil => id
  | cons k X R => by simp [Lt, lt_irr X, lt_irr R]
theorem lt_tr : ∀ {a b c}, Lt a b → Lt b c → Lt a c
  | nil, cons _ _ _, cons _ _ _ => fun _ _ => trivial
  | nil, nil, _ => fun h => h.elim
  | cons _ _ _, nil, _ => fun h => h.elim
  | _, cons _ _ _, nil => fun _ h => h.elim
  | cons k X R, cons k' X' R', cons k2 X2 R2 => by
    intro h g
    rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩ <;> rcases g with g | ⟨rfl, g | ⟨rfl, g⟩⟩
    · exact .inl (h.trans g)
    · exact .inl h
    · exact .inl h
    · exact .inl g
    · exact .inr ⟨rfl, .inl (lt_tr h g)⟩
    · exact .inr ⟨rfl, .inl h⟩
    · exact .inl g
    · exact .inr ⟨rfl, .inl g⟩
    · exact .inr ⟨rfl, .inr ⟨rfl, lt_tr h g⟩⟩
theorem lt_tot : ∀ a b, Lt a b ∨ a = b ∨ Lt b a
  | nil, nil => .inr (.inl rfl)
  | nil, cons _ _ _ => .inl trivial
  | cons _ _ _, nil => .inr (.inr trivial)
  | cons k X R, cons k' X' R' => by
    rcases lt_trichotomy k k' with h | rfl | h
    · exact .inl (.inl h)
    · rcases lt_tot X X' with h | rfl | h
      · exact .inl (.inr ⟨rfl, .inl h⟩)
      · rcases lt_tot R R' with h | rfl | h
        · exact .inl (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))
      · exact .inr (.inr (.inr ⟨rfl, .inl h⟩))
    · exact .inr (.inr (.inl h))
noncomputable instance : LinearOrder T where
  le a b := a = b ∨ Lt a b
  lt := Lt
  le_refl a := .inl rfl
  le_trans a b c := by
    rintro (rfl | h) (rfl | g)
    · exact .inl rfl
    · exact .inr g
    · exact .inr h
    · exact .inr (lt_tr h g)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨.inr h, ?_⟩
      rintro (rfl | g)
      · exact lt_irr _ h
      · exact lt_irr _ (lt_tr h g)
    · rintro ⟨rfl | h, g⟩
      · exact absurd (.inl rfl) g
      · exact h
  le_antisymm a b := by
    rintro (rfl | h) (g | g)
    · rfl
    · rfl
    · exact g.symm
    · exact absurd (lt_tr h g) (lt_irr _)
  le_total a b := by
    rcases lt_tot a b with h | rfl | h
    · exact .inl (.inr h)
    · exact .inl (.inl rfl)
    · exact .inr (.inr h)
  toDecidableLE := Classical.decRel _
end T
open T
/-- A child: kind, then contents. -/
abbrev Ch := ℕ ×ₗ T
abbrev ch (k : ℕ) (X : T) : Ch := toLex (k, X)
theorem ch_lt {k X k' X'} : ch k X < ch k' X' ↔ k < k' ∨ k = k' ∧ X < X' := Prod.Lex.lt_iff
/-- `f` in front of `R`. -/
def cn (f : Ch) (R : T) : T := cons (ofLex f).1 (ofLex f).2 R
theorem T.ind {p : T → Prop} (h : p nil) (h' : ∀ f R, p R → p (cn f R)) : ∀ V, p V
  | nil => h
  | cons k X R => h' (ch k X) R (T.ind h h' R)
theorem T.ca (V : T) : V = nil ∨ ∃ f R, V = cn f R := by
  cases V with
  | nil => exact .inl rfl
  | cons k X R => exact .inr ⟨ch k X, R, rfl⟩
theorem nil_lt (f R) : nil < cn f R := trivial
theorem nil_le (V : T) : nil ≤ V := by
  rcases V.ca with rfl | ⟨f, R, rfl⟩
  exacts [le_rfl, (nil_lt f R).le]
theorem not_lt_nil (V : T) : ¬ V < nil := (nil_le V).not_gt
theorem cn_lt {f R f' R'} : cn f R < cn f' R' ↔ f < f' ∨ f = f' ∧ R < R' := by
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective f
  obtain ⟨⟨k', X'⟩, rfl⟩ := toLex.surjective f'
  rw [Prod.Lex.lt_iff]
  change (k < k' ∨ k = k' ∧ (X < X' ∨ X = X' ∧ R < R')) ↔ (k < k' ∨ k = k' ∧ X < X') ∨ toLex (k, X) = toLex (k', X') ∧ R < R'
  rw [toLex_inj, Prod.mk.injEq]; tauto
theorem cn_inj {f R f' R'} : cn f R = cn f' R' ↔ f = f' ∧ R = R' := by
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective f
  obtain ⟨⟨k', X'⟩, rfl⟩ := toLex.surjective f'
  change cons k X R = cons k' X' R' ↔ _
  rw [toLex_inj, Prod.mk.injEq, T.cons.injEq]; tauto
theorem cn_le {f R f' R'} : cn f R ≤ cn f' R' ↔ f < f' ∨ f = f' ∧ R ≤ R' := by
  rw [le_iff_lt_or_eq, cn_lt, cn_inj, le_iff_lt_or_eq]; tauto

/-! ## Adding a child -/
noncomputable def add : T → Ch → T
  | nil, e => cn e nil
  | cons k X R, e => if ch k X < e then cn e nil else cons k X (add R e)
theorem add_nil (e) : add nil e = cn e nil := rfl
theorem add_lt {f e} (R) (h : f < e) : add (cn f R) e = cn e nil := if_pos h
theorem add_ge {f e} (R) (h : e ≤ f) : add (cn f R) e = cn f (add R e) := if_neg h.not_gt
theorem lt_add (V e) : V < add V e := by
  induction V using T.ind with
  | h => exact nil_lt _ _
  | h' f R ih =>
    rcases lt_or_ge f e with h | h
    · rw [add_lt R h]; exact cn_lt.2 (.inl h)
    · rw [add_ge R h]; exact cn_lt.2 (.inr ⟨rfl, ih⟩)
theorem add_mono_right {V e' e} (h : e' < e) : add V e' < add V e := by
  induction V using T.ind with
  | h => exact cn_lt.2 (.inl h)
  | h' f R ih =>
    rcases lt_or_ge f e' with g | g
    · rw [add_lt R g, add_lt R (g.trans h)]; exact cn_lt.2 (.inl h)
    · rw [add_ge R g]
      rcases lt_or_ge f e with g' | g'
      · rw [add_lt R g']; exact cn_lt.2 (.inl g')
      · rw [add_ge R g']; exact cn_lt.2 (.inr ⟨rfl, ih⟩)
theorem add_mono_left {V W : T} (h : V ≤ W) (e) : add V e ≤ add W e := by
  induction V using T.ind generalizing W with
  | h =>
    rcases W.ca with rfl | ⟨f, R, rfl⟩
    · exact le_rfl
    · rcases lt_or_ge f e with g | g
      · rw [add_lt R g]; rfl
      · rw [add_ge R g]; exact cn_le.2 ((eq_or_lt_of_le g).elim (fun h => .inr ⟨h, nil_le _⟩) .inl)
  | h' f R ih =>
    rcases W.ca with rfl | ⟨f', R', rfl⟩
    · exact absurd h (nil_lt _ _).not_ge
    · rcases cn_le.1 h with h | ⟨rfl, l⟩
      · rcases lt_or_ge f' e with g | g
        · rw [add_lt R' g, add_lt R (h.trans g)]
        · rw [add_ge R' g]
          rcases lt_or_ge f e with g' | g'
          · rw [add_lt R g']; exact cn_le.2 ((eq_or_lt_of_le g).elim (fun h => .inr ⟨h, nil_le _⟩) .inl)
          · rw [add_ge R g']; exact cn_le.2 (.inl h)
      · rcases lt_or_ge f e with g | g
        · rw [add_lt R g, add_lt R' g]
        · rw [add_ge R g, add_ge R' g]; exact cn_le.2 (.inr ⟨rfl, ih l⟩)
/-- What is smaller than `V` with `e` stays so if something smaller than `e` is added. -/
theorem add_below {V W : T} {e e'} (h : W < add V e) (g : e' < e) : add W e' < add V e := by
  have key : ∀ {W}, W < cn e nil → add W e' < cn e nil := by
    intro W h
    rcases W.ca with rfl | ⟨f, R, rfl⟩
    · exact cn_lt.2 (.inl g)
    · have h1 : f < e := (cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _)
      rcases lt_or_ge f e' with q | q
      · rw [add_lt R q]; exact cn_lt.2 (.inl g)
      · rw [add_ge R q]; exact cn_lt.2 (.inl h1)
  induction V using T.ind generalizing W with
  | h => exact key h
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q] at h ⊢; exact key h
    · rw [add_ge R q] at h ⊢
      rcases W.ca with rfl | ⟨f', R', rfl⟩
      · exact cn_lt.2 (.inl (g.trans_le q))
      · rcases cn_lt.1 h with h | ⟨rfl, l⟩
        · rcases lt_or_ge f' e' with r | r
          · rw [add_lt R' r]; exact cn_lt.2 (.inl (g.trans_le q))
          · rw [add_ge R' r]; exact cn_lt.2 (.inl h)
        · rw [add_ge R' (g.le.trans q)]; exact cn_lt.2 (.inr ⟨rfl, ih l⟩)
theorem add_add {V : T} {d e} (h : d < e) : add (add V d) e = add V e := by
  induction V using T.ind with
  | h => exact add_lt _ h
  | h' f R ih =>
    rcases lt_or_ge f d with q | q
    · rw [add_lt R q, add_lt _ h, add_lt R (q.trans h)]
    · rw [add_ge R q]
      rcases lt_or_ge f e with r | r
      · rw [add_lt _ r, add_lt _ r]
      · rw [add_ge _ r, add_ge _ r, ih]

/-- `f` is a child of the row. -/
def Mem (c : Ch) : T → Prop | nil => False | cons k X R => c = ch k X ∨ Mem c R
theorem mem_cn {c f R} : Mem c (cn f R) ↔ c = f ∨ Mem c R := Iff.rfl
theorem fin_ev {p : Ch → ℕ → Prop} (g : T) (h : ∀ c, Mem c g → ∀ᶠ n in atTop, p c n) : ∀ᶠ n in atTop, ∀ c, Mem c g → p c n := by
  induction g using T.ind with
  | h => exact .of_forall fun _ _ h => h.elim
  | h' f R ih =>
    filter_upwards [h f (.inl rfl), ih fun c hc => h c (.inr hc)] with n h1 h2
    rintro c (rfl | hc)
    exacts [h1, h2 c hc]
/-- If each child of `g` that is smaller than `e` is smaller than `e'`, then `g < V + e` gives `g < V + e'`. -/
theorem cof {g V : T} {e e'} (h : g < add V e) (H : ∀ c, Mem c g → c < e → c < e') : g < add V e' := by
  induction V using T.ind generalizing g with
  | h =>
    rcases g.ca with rfl | ⟨f, R, rfl⟩
    · exact nil_lt _ _
    · exact cn_lt.2 (.inl (H f (.inl rfl) ((cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _))))
  | h' f R ih =>
    rcases g.ca with rfl | ⟨c, S, rfl⟩
    · exact (nil_le _).trans_lt (lt_add _ _)
    · rcases lt_or_ge f e with q | q
      · rw [add_lt R q] at h
        have h1 := H c (.inl rfl) ((cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _))
        rcases lt_or_ge f e' with r | r
        · rw [add_lt R r]; exact cn_lt.2 (.inl h1)
        · rw [add_ge R r]; exact cn_lt.2 (.inl (h1.trans_le r))
      · rw [add_ge R q] at h
        rcases lt_or_ge f e' with r | r
        · rw [add_lt R r]
          rcases cn_lt.1 h with h | ⟨rfl, l⟩
          · exact cn_lt.2 (.inl (h.trans r))
          · exact cn_lt.2 (.inl r)
        · rw [add_ge R r]
          rcases cn_lt.1 h with h | ⟨rfl, l⟩
          · exact cn_lt.2 (.inl h)
          · exact cn_lt.2 (.inr ⟨rfl, ih l fun c hc => H c (.inr hc)⟩)
/-- All children are at least `e`. -/
def Big (e : Ch) (V : T) : Prop := ∀ c, Mem c V → e ≤ c
theorem big_cn {e f R} : Big e (cn f R) ↔ e ≤ f ∧ Big e R := by
  simp only [Big, mem_cn, forall_eq_or_imp]
theorem below_big {b W : T} {e e'} (hb : Big e b) (h : W < b) (g : e' < e) : add W e' < b := by
  induction b using T.ind generalizing W with
  | h => exact absurd h (not_lt_nil _)
  | h' f R ih =>
    obtain ⟨h1, h2⟩ := big_cn.1 hb
    rcases W.ca with rfl | ⟨f', R', rfl⟩
    · exact cn_lt.2 (.inl (g.trans_le h1))
    · rcases cn_lt.1 h with h | ⟨rfl, l⟩
      · rcases lt_or_ge f' e' with r | r
        · rw [add_lt R' r]; exact cn_lt.2 (.inl (g.trans_le h1))
        · rw [add_ge R' r]; exact cn_lt.2 (.inl h)
      · rw [add_ge R' (g.le.trans h1)]; exact cn_lt.2 (.inr ⟨rfl, ih h2 l⟩)
theorem add_le_big {b W : T} {e} (hb : Big e b) (h : W < b) : add W e ≤ b := by
  induction b using T.ind generalizing W with
  | h => exact absurd h (not_lt_nil _)
  | h' f R ih =>
    obtain ⟨h1, h2⟩ := big_cn.1 hb
    have q : cn e nil ≤ cn f R := cn_le.2 ((eq_or_lt_of_le h1).elim (fun h => .inr ⟨h, nil_le _⟩) .inl)
    rcases W.ca with rfl | ⟨f', R', rfl⟩
    · exact q
    · rcases cn_lt.1 h with h | ⟨rfl, l⟩
      · rcases lt_or_ge f' e with r | r
        · rw [add_lt R' r]; exact q
        · rw [add_ge R' r]; exact cn_le.2 (.inl h)
      · rw [add_ge R' h1]; exact cn_le.2 (.inr ⟨rfl, ih h2 l⟩)
/-- The children from the left as long as they are at least `e`. -/
noncomputable def cut (e : Ch) : T → T | nil => nil | cons k X R => if ch k X < e then nil else cons k X (cut e R)
theorem cut_lt {f e} (R) (h : f < e) : cut e (cn f R) = nil := if_pos h
theorem cut_ge {f e} (R) (h : e ≤ f) : cut e (cn f R) = cn f (cut e R) := if_neg h.not_gt
theorem cut_big (e V) : Big e (cut e V) := by
  induction V using T.ind with
  | h => exact fun _ h => h.elim
  | h' f R ih =>
    rcases lt_or_ge f e with h | h
    · rw [cut_lt R h]; exact fun _ h => h.elim
    · rw [cut_ge R h]; exact big_cn.2 ⟨h, ih⟩
theorem cut_add (e V) : add (cut e V) e = add V e := by
  induction V using T.ind with
  | h => rfl
  | h' f R ih =>
    rcases lt_or_ge f e with h | h
    · rw [cut_lt R h, add_lt R h]; rfl
    · rw [cut_ge R h, add_ge _ h, add_ge _ h, ih]
theorem cut_less {e V} (h : ¬ Big e V) : cut e V < V := by
  induction V using T.ind with
  | h => exact absurd (fun _ h => h.elim) h
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [cut_lt R q]; exact nil_lt _ _
    · rw [cut_ge R q]; exact cn_lt.2 (.inr ⟨rfl, ih fun c => h (big_cn.2 ⟨q, c⟩)⟩)
theorem big_of_lt {b V : T} {e e'} (hb : Big e b) (g : e' < e) (h : b < add V e') : b ≤ V := by
  induction b using T.ind generalizing V with
  | h => exact nil_le _
  | h' f R ih =>
    obtain ⟨h1, h2⟩ := big_cn.1 hb
    have q : ¬ cn f R < cn e' nil := fun h => (cn_lt.1 h).elim (fun h => absurd (h.trans g) h1.not_gt) fun h => not_lt_nil _ h.2
    rcases V.ca with rfl | ⟨f', R', rfl⟩
    · exact absurd h q
    · rcases lt_or_ge f' e' with r | r
      · rw [add_lt R' r] at h; exact absurd h q
      · rw [add_ge R' r] at h
        rcases cn_lt.1 h with h | ⟨rfl, l⟩
        · exact cn_le.2 (.inl h)
        · exact cn_le.2 (.inr ⟨rfl, ih h2 l⟩)

/-! ## The greatest contents seen, and the contents of a point of kind 0 -/
noncomputable def later (a b : T × Bool) : T × Bool := if b.1 ≤ a.1 then (a.1, false) else b
open Classical in
noncomputable def put (V : T) (e : Ch) (m : T × Bool) : T :=
  if m.1 < add V e then add V e else if m.2 = true ∧ Big e m.1 then m.1 else add m.1 e
theorem later_fst (a b) : (later a b).1 = max a.1 b.1 := by
  unfold later; split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (not_le.1 h).le).symm
theorem put_ge (V e m) : add V e ≤ put V e m := by
  unfold put; split_ifs with h h'
  · exact le_rfl
  · exact not_lt.1 h
  · exact (not_lt.1 h).trans (lt_add _ _).le
theorem put_seen (V e m) : m.1 ≤ put V e m := by
  unfold put; split_ifs with h h'
  · exact h.le
  · exact le_rfl
  · exact (lt_add _ _).le
theorem put_seen' (V e) {m : T × Bool} (h : m.2 = false) : m.1 < put V e m := by
  unfold put; split_ifs with h1 h'
  · exact h1
  · rw [h] at h'; exact absurd h'.1 (by simp)
  · exact lt_add _ _
theorem put_le {V e} {m : T × Bool} (h : m.1 ≤ V) : put V e m = add V e := if_pos (h.trans_lt (lt_add _ _))
theorem lt_put (V e m) : V < put V e m := (lt_add V e).trans_le (put_ge V e m)
/-- `K` with `e` is at most what `put` gives if at least `K` is seen. -/
theorem put_base {V K : T} {e e0} {m : T × Bool} (h : K < m.1 ∨ K ≤ m.1 ∧ m.2 = false) (hK : Big e0 K) (g : e < e0) : add K e ≤ put V e m := by
  have h0 : K ≤ m.1 := h.elim le_of_lt And.left
  unfold put; split_ifs with h1 h2
  · exact add_mono_left (big_of_lt hK g (h0.trans_lt h1)) e
  · rcases h with h | h
    · exact add_le_big h2.2 h
    · rw [h.2] at h2; exact absurd h2.1 (by simp)
  · exact add_mono_left h0 e
theorem put_base' {V K : T} {e} {m : T × Bool} (h : K < m.1 ∨ K ≤ m.1 ∧ m.2 = false) (hK : add V e ≤ K) : add K e ≤ put V e m := by
  have h0 : K ≤ m.1 := h.elim le_of_lt And.left
  unfold put; rw [if_neg (hK.trans h0).not_gt]; split_ifs with h2
  · rcases h with h | h
    · exact add_le_big h2.2 h
    · rw [h.2] at h2; exact absurd h2.1 (by simp)
  · exact add_mono_left h0 e
theorem put_down {V B : T} {e e'} {m : T × Bool} (hV : V ≤ B) (g : e' < e) (h : m.1 < add B e) : put V e' m < add B e := by
  unfold put; split_ifs
  · exact (add_mono_right g).trans_le (add_mono_left hV e)
  · exact h
  · exact add_below h g
/-- Without a swallowed part at the end the value has the form `B` with `e`. -/
theorem put_form {V e} {m : T × Bool} (h : m.2 = false ∨ ¬ Big e m.1) :
    ∃ B, put V e m = add B e ∧ V ≤ B ∧ (B = V ∨ B = m.1 ∧ add V e ≤ B) := by
  unfold put; split_ifs with h1 h2
  · exact ⟨V, rfl, le_rfl, .inl rfl⟩
  · rcases h with h | h
    · rw [h] at h2; exact absurd h2.1 (by simp)
    · exact absurd h2.2 h
  · exact ⟨m.1, rfl, (lt_add _ _).le.trans (not_lt.1 h1), .inr ⟨rfl, not_lt.1 h1⟩⟩

/-! ## Normal terms -/
/-- `x` is the contents of a point of kind 0 in the row, reached through points of other kinds. -/
def Gp (x : T) : T → Prop | nil => False | cons k X R => (k = 0 ∧ x = X ∨ k ≠ 0 ∧ Gp x X) ∨ Gp x R
def Gc (x : T) (c : Ch) : Prop := (ofLex c).1 = 0 ∧ x = (ofLex c).2 ∨ (ofLex c).1 ≠ 0 ∧ Gp x (ofLex c).2
def Nd : T → Prop
  | nil => True
  | cons k X R => (Nd X ∧ (k = 0 → ∀ x, Gp x X → x < X)) ∧ (∀ c, Mem c R → c ≤ ch k X) ∧ Nd R
def N0 (X : T) : Prop := Nd X ∧ ∀ x, Gp x X → x < X
def Nc (c : Ch) : Prop := Nd (ofLex c).2 ∧ ((ofLex c).1 = 0 → ∀ x, Gp x (ofLex c).2 → x < (ofLex c).2)
theorem gp_cn {x f R} : Gp x (cn f R) ↔ Gc x f ∨ Gp x R := Iff.rfl
theorem nd_cn {f R} : Nd (cn f R) ↔ Nc f ∧ (∀ c, Mem c R → c ≤ f) ∧ Nd R := Iff.rfl
theorem n0_nil : N0 nil := ⟨trivial, fun _ h => h.elim⟩
theorem mem_add {c V e} (h : Mem c (add V e)) : Mem c V ∨ c = e := by
  induction V using T.ind with
  | h => exact h.elim .inr False.elim
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q] at h; exact h.elim .inr False.elim
    · rw [add_ge R q] at h
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (ih h).imp .inr id
theorem mem_self (V e) : Mem e (add V e) := by
  induction V using T.ind with
  | h => exact .inl rfl
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q]; exact .inl rfl
    · rw [add_ge R q]; exact .inr ih
theorem nd_add {V e} (h : Nd V) (he : Nc e) : Nd (add V e) := by
  induction V using T.ind with
  | h => exact ⟨he, fun _ h => h.elim, trivial⟩
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q]; exact ⟨he, fun _ h => h.elim, trivial⟩
    · rw [add_ge R q]
      exact ⟨h.1, fun c hc => (mem_add hc).elim (h.2.1 c) (fun h => h ▸ q), ih h.2.2⟩
theorem gp_add {x V e} (h : Gp x (add V e)) : Gp x V ∨ Gc x e := by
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
theorem gp_mem {x V c} (hc : Mem c V) (h : Gc x c) : Gp x V := by
  induction V using T.ind with
  | h => exact hc.elim
  | h' f R ih =>
    rcases hc with rfl | hc
    exacts [.inl h, .inr (ih hc)]
theorem n0_part {x} : ∀ {V}, Nd V → Gp x V → N0 x
  | nil, _, h => h.elim
  | cons k X R, hn, h => by
    rcases h with (⟨h0, rfl⟩ | ⟨h0, h⟩) | h
    · exact ⟨hn.1.1, hn.1.2 h0⟩
    · exact n0_part hn.1.1 h
    · exact n0_part hn.2.2 h
def sz : T → ℕ | nil => 0 | cons _ X R => sz X + sz R + 1
theorem sz_part {x} : ∀ {V}, Gp x V → sz x < sz V
  | nil, h => h.elim
  | cons k X R, h => by
    rcases h with (⟨h0, rfl⟩ | ⟨h0, h⟩) | h
    · simp only [sz]; omega
    · have := sz_part h; simp only [sz]; omega
    · have := sz_part h; simp only [sz]; omega
theorem gp_ev {p : T → ℕ → Prop} : ∀ (g : T), (∀ x, Gp x g → ∀ᶠ n in atTop, p x n) → ∀ᶠ n in atTop, ∀ x, Gp x g → p x n
  | nil, _ => .of_forall fun _ _ h => h.elim
  | cons k X R, h => by
    have h2 := gp_ev R fun x hx => h x (.inr hx)
    by_cases h0 : k = 0
    · filter_upwards [h X (.inl (.inl ⟨h0, rfl⟩)), h2] with n a b
      rintro x ((⟨_, rfl⟩ | ⟨c, _⟩) | q)
      exacts [a, absurd h0 c, b x q]
    · filter_upwards [gp_ev X fun x hx => h x (.inl (.inr ⟨h0, hx⟩)), h2] with n a b
      rintro x ((⟨c, _⟩ | ⟨_, q⟩) | q)
      exacts [absurd c h0, a x q, b x q]
theorem mem_cut {c e V} (h : Mem c (cut e V)) : Mem c V := by
  induction V using T.ind with
  | h => exact h.elim
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [cut_lt R q] at h; exact h.elim
    · rw [cut_ge R q] at h; exact h.imp id ih
theorem gp_cut {x e V} (h : Gp x (cut e V)) : Gp x V := by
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
theorem gp_prefix {x e V g} (h1 : cut e V ≤ g) (h2 : g < V) (h : Gp x (cut e V)) : Gp x g := by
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
theorem n0_cut {e V} (h : N0 V) : N0 (cut e V) := by
  refine ⟨nd_cut h.1, fun x hx => ?_⟩
  by_contra c
  have a := gp_prefix (not_lt.1 c) (h.2 x (gp_cut hx)) hx
  exact lt_irrefl _ ((n0_part h.1 (gp_cut hx)).2 x a)
theorem n0_put {V e} {m : T × Bool} (h : N0 V) (he : Nc e) (hm : N0 m.1) (hs : ∀ x, Gc x e → x ≤ m.1) : N0 (put V e m) := by
  unfold put; split_ifs with h1 h2
  · exact ⟨nd_add h.1 he, fun x hx => (gp_add hx).elim (fun a => (h.2 x a).trans (lt_add _ _)) fun a => (hs x a).trans_lt h1⟩
  · exact hm
  · exact ⟨nd_add hm.1 he, fun x hx => (gp_add hx).elim (fun a => (hm.2 x a).trans (lt_add _ _)) fun a => (hs x a).trans_lt (lt_add _ _)⟩

/-! ## The values of a forest -/
structure D where
  v0 : T
  v1 : T
  s : T × Bool
/-- What a point of kind `k` with contents of values `d` is as a child, and what is seen in it. -/
def chd (k : ℕ) (d : D) : Ch × (T × Bool) := match k with | 0 => (ch 0 d.v0, (d.v0, true)) | _ + 1 => (ch 1 d.v1, d.s)
noncomputable def app (a : D) (c : Ch × (T × Bool)) : D := ⟨put a.v0 c.1 c.2, add a.v1 c.1, later a.s c.2⟩
noncomputable def dat : F → D | F.nil => ⟨nil, nil, (nil, false)⟩ | F.pt S k X => app (dat S) (chd k (dat X))
structure Good (d : D) : Prop where
  h0 : N0 d.v0
  h1 : Nd d.v1
  hs : N0 d.s.1
  hg : ∀ x, Gp x d.v1 → x ≤ d.s.1
structure GoodC (c : Ch × (T × Bool)) : Prop where
  h1 : Nc c.1
  hs : N0 c.2.1
  hg : ∀ x, Gc x c.1 → x ≤ c.2.1
theorem good_chd {k d} (h : Good d) : GoodC (chd k d) := by
  cases k with
  | zero => exact ⟨⟨h.h0.1, fun _ => h.h0.2⟩, h.h0, fun x hx => hx.elim (fun a => a.2.le) fun a => absurd rfl a.1⟩
  | succ k => exact ⟨⟨h.h1, fun a => absurd a (by simp [chd])⟩, h.hs, fun x hx => hx.elim (fun a => absurd a.1 (by simp [chd])) fun a => h.hg x a.2⟩
theorem good_app {a c} (h : Good a) (g : GoodC c) : Good (app a c) := by
  refine ⟨n0_put h.h0 g.h1 g.hs g.hg, nd_add h.h1 g.h1, ?_, fun x hx => ?_⟩
  · change N0 (later _ _).1
    rw [later_fst]; rcases max_choice a.s.1 c.2.1 with q | q <;> rw [q]
    exacts [h.hs, g.hs]
  · change x ≤ (later _ _).1
    rw [later_fst]; exact (gp_add hx).elim (fun a => (h.hg x a).trans (le_max_left _ _)) fun a => (g.hg x a).trans (le_max_right _ _)
theorem good_dat (X) : Good (dat X) := by
  induction X with
  | nil => exact ⟨n0_nil, trivial, n0_nil, fun _ h => h.elim⟩
  | pt S k X i j => exact good_app i (good_chd j)

/-! ## Limits -/
/-- More than `g` is seen, or `g`, and not at the end only. -/
def Ov (g : T) (m : T × Bool) : Prop := g < m.1 ∨ g ≤ m.1 ∧ m.2 = false
theorem ov_put {g V e m} (h : Ov g m) : g < put V e m :=
  h.elim (fun h => h.trans_le (put_seen V e m)) fun h => h.1.trans_lt (put_seen' V e h.2)
def M (m : T × Bool) (mn : ℕ → T × Bool) : Prop :=
  (m.2 = false ∧ (∀ n, (mn n).1 = m.1) ∧ ∀ᶠ n in atTop, (mn n).2 = false) ∨
  (m.2 = true ∧ (∀ n, (mn n).1 < m.1) ∧ ∀ g, N0 g → g < m.1 → ∀ᶠ n in atTop, Ov g (mn n))
structure CL (c : Ch × (T × Bool)) (c' : ℕ → Ch × (T × Bool)) : Prop where
  lt : ∀ n, (c' n).1 < c.1
  co : ∀ g, Nc g → g < c.1 → ∀ᶠ n in atTop, g < (c' n).1
  m : M c.2 fun n => (c' n).2
structure RL (d : D) (d' : ℕ → D) : Prop where
  lt1 : ∀ n, (d' n).v1 < d.v1
  co1 : ∀ g, Nd g → g < d.v1 → ∀ᶠ n in atTop, g < (d' n).v1
  lt0 : ∀ n, (d' n).v0 < d.v0
  co0 : ∀ g, N0 g → g < d.v0 → ∀ᶠ n in atTop, g < (d' n).v0
  m : M d.s fun n => (d' n).s
theorem cof_ev {g V e} {e' : ℕ → Ch} (hg : Nd g) (h : g < add V e) (H : ∀ g, Nc g → g < e → ∀ᶠ n in atTop, g < e' n) :
    ∀ᶠ n in atTop, g < add V (e' n) := by
  have := fin_ev (p := fun c n => c < e → c < e' n) g fun c hc => by
    by_cases q : c < e
    · exact (H c (nd_mem hg hc) q).mono fun n h _ => h
    · exact .of_forall fun n h => absurd h q
  exact this.mono fun n h' => cof h h'
theorem m_le {m mn} (h : M m mn) (n) : (mn n).1 ≤ m.1 := h.elim (fun h => (h.2.1 n).le) fun h => (h.2.1 n).le
theorem m_later {a m mn} (h : M m mn) : M (later a m) fun n => later a (mn n) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨?_, fun n => by rw [later_fst, later_fst, h2], h3.mono fun n h => ?_⟩
    · unfold later; split_ifs <;> [rfl; exact h1]
    · change (later _ _).2 = _; unfold later; split_ifs <;> [rfl; exact h]
  · by_cases q : m.1 ≤ a.1
    · left
      have e : later a m = (a.1, false) := if_pos q
      have e' : ∀ n, later a (mn n) = (a.1, false) := fun n => if_pos ((h2 n).le.trans q)
      simp [e, e']
    · right
      have e : later a m = m := if_neg q
      rw [e]
      refine ⟨h1, fun n => by rw [later_fst]; exact max_lt (not_le.1 q) (h2 n), fun g hg l => (h3 g hg l).mono fun n h => ?_⟩
      change Ov g (later a (mn n))
      unfold later; split_ifs with r
      · exact .inr ⟨(h.elim le_of_lt And.left).trans r, rfl⟩
      · exact h
theorem put_lim {V c c'} (hc : GoodC c) (h : CL c c') :
    (∀ n, put V (c' n).1 (c' n).2 < put V c.1 c.2) ∧
    ∀ g, N0 g → g < put V c.1 c.2 → ∀ᶠ n in atTop, g < put V (c' n).1 (c' n).2 := by
  obtain ⟨e, m⟩ := c
  obtain ⟨lt, co, hm⟩ := h
  dsimp only at lt co hm hc ⊢
  by_cases h1 : m.1 < add V e
  · rw [show put V e m = add V e from if_pos h1]
    exact ⟨fun n => put_down le_rfl (lt n) ((m_le hm n).trans_lt h1), fun g hg l =>
      (cof_ev hg.1 l co).mono fun n h => h.trans_le (put_ge _ _ _)⟩
  have h1' := not_lt.1 h1
  by_cases h2 : m.2 = true ∧ Big e m.1
  · rw [show put V e m = m.1 by unfold put; rw [if_neg h1, if_pos h2]]
    rcases hm with ⟨q, _⟩ | ⟨_, l1, l2⟩
    · rw [q] at h2; exact absurd h2.1 (by simp)
    · refine ⟨fun n => ?_, fun g hg l => (l2 g hg l).mono fun n h => ov_put h⟩
      unfold put; split_ifs
      · exact (add_mono_right (lt n)).trans_le h1'
      · exact l1 n
      · exact below_big h2.2 (l1 n) (lt n)
  · rw [show put V e m = add m.1 e by unfold put; rw [if_neg h1, if_neg h2]]
    refine ⟨fun n => put_down ((lt_add V e).le.trans h1') (lt n) ((m_le hm n).trans_lt (lt_add _ _)), fun g hg l => ?_⟩
    rcases hm with ⟨q, l1, l2⟩ | ⟨q, l1, l2⟩
    · filter_upwards [cof_ev hg.1 l co, l2] with n a b
      exact a.trans_le (put_base' (.inr ⟨(l1 n).ge, b⟩) ((add_mono_right (lt n)).le.trans h1'))
    · have nb : ¬ Big e m.1 := fun b => h2 ⟨q, b⟩
      rw [← cut_add] at l
      filter_upwards [cof_ev hg.1 l co, l2 _ (n0_cut hc.hs) (cut_less nb)] with n a b
      exact a.trans_le (put_base b (cut_big _ _) (lt n))
theorem cl_rl {a c c'} (hc : GoodC c) (h : CL c c') : RL (app a c) fun n => app a (c' n) :=
  ⟨fun n => add_mono_right (h.lt n), fun _ hg l => cof_ev hg l h.co, (put_lim hc h).1, (put_lim hc h).2, m_later h.m⟩
theorem cl_zero {d : D} {d' : ℕ → D} (l : ∀ n, (d' n).v0 < d.v0) (c : ∀ g, N0 g → g < d.v0 → ∀ᶠ n in atTop, g < (d' n).v0) :
    CL (chd 0 d) fun n => chd 0 (d' n) := by
  refine ⟨fun n => ch_lt.2 (.inr ⟨rfl, l n⟩), fun g hg h => ?_, .inr ⟨rfl, l, fun g hg h => (c g hg h).mono fun n h => .inl h⟩⟩
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
  rcases ch_lt.1 h with h | ⟨rfl, q⟩
  · exact absurd h (Nat.not_lt_zero _)
  · exact (c X ⟨hg.1, hg.2 rfl⟩ q).mono fun n h => ch_lt.2 (.inr ⟨rfl, h⟩)
theorem rl_cl {d d'} (h : RL d d') (k) : CL (chd k d) fun n => chd k (d' n) := by
  cases k with
  | zero => exact cl_zero h.lt0 h.co0
  | succ k =>
    refine ⟨fun n => ch_lt.2 (.inr ⟨rfl, h.lt1 n⟩), fun g hg l => ?_, h.m⟩
    obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
    rcases ch_lt.1 l with l | ⟨rfl, q⟩
    · exact .of_forall fun n => ch_lt.2 (.inl l)
    · exact (h.co1 X hg.1 q).mono fun n h => ch_lt.2 (.inr ⟨rfl, h⟩)
theorem climb {X : F} {X' : ℕ → F} (h : RL (dat X) fun n => dat (X' n)) (B : Ctx) : RL (dat (plug B X)) fun n => dat (plug B (X' n)) := by
  induction B generalizing X X' with
  | nil => exact h
  | cons f B ih => exact ih (cl_rl (good_chd (good_dat X)) (rl_cl h f.2))

/-! ## A leaf of kind 0: copies -/
noncomputable def rp (V : T) (d : Ch) : ℕ → T | 0 => V | n + 1 => add (rp V d n) d
theorem rp_succ (V d n) : rp V d (n + 1) = rp (add V d) d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rp, ih, rp]
theorem rp_cn {f d} (R) (h : d ≤ f) (n) : rp (cn f R) d n = cn f (rp R d n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rp, ih, add_ge _ h, rp]
theorem rp_mono {V W : T} (h : V ≤ W) (d n) : rp V d n ≤ rp W d n := by
  induction n with
  | zero => exact h
  | succ n ih => exact add_mono_left ih d
theorem rp_small {g : T} {d} (h : ∀ c, Mem c g → c ≤ d) : ∀ V n, sz g < n → g < rp V d n := by
  induction g using T.ind with
  | h =>
    intro V n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (nil_le _).trans_lt (lt_add _ _)
  | h' f R ih =>
    intro V n hn
    have hd := h f (.inl rfl)
    have ih := ih fun c hc => h c (.inr hc)
    have hz : sz R + 1 < n := by have : sz (cn f R) = sz (ofLex f).2 + sz R + 1 := rfl
                                 omega
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h0 : cn f R < cn d (rp nil d n) := by
      rcases hd.lt_or_eq with q | rfl
      · exact cn_lt.2 (.inl q)
      · exact cn_lt.2 (.inr ⟨rfl, ih _ _ (by omega)⟩)
    rcases V.ca with rfl | ⟨f', R', rfl⟩
    · rw [rp_succ, add_nil, rp_cn _ le_rfl]; exact h0
    · rcases lt_or_ge f' d with q | q
      · rw [rp_succ, add_lt _ q, rp_cn _ le_rfl]; exact h0
      · rw [rp_cn _ q]
        rcases (hd.trans q).lt_or_eq with r | rfl
        · exact cn_lt.2 (.inl r)
        · exact cn_lt.2 (.inr ⟨rfl, ih _ _ (by omega)⟩)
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

/-- The least child. -/
abbrev o : Ch := ch 0 nil
theorem o_le (f : Ch) : o ≤ f := by
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective f
  rw [← not_lt, ch_lt]
  rintro (h | ⟨_, h⟩)
  exacts [Nat.not_lt_zero _ h, not_lt_nil _ h]
theorem le_of_lt_succ {x V : T} (h : x < add V o) : x ≤ V := by
  induction V using T.ind generalizing x with
  | h =>
    rcases x.ca with rfl | ⟨f, R, rfl⟩
    · exact le_rfl
    · exact ((cn_lt.1 h).elim (fun h => absurd h (o_le f).not_gt) fun h => absurd h.2 (not_lt_nil _))
  | h' f R ih =>
    rw [add_ge R (o_le f)] at h
    rcases x.ca with rfl | ⟨f', R', rfl⟩
    · exact nil_le _
    · rcases cn_lt.1 h with h | ⟨rfl, l⟩
      exacts [cn_le.2 (.inl h), cn_le.2 (.inr ⟨rfl, ih l⟩)]

theorem dat_leaf (S : F) (k) : dat (F.pt S k F.nil) = app (dat S) (chd k ⟨nil, nil, (nil, false)⟩) := rfl
theorem later_nil (a : T × Bool) (b) : later a (nil, b) = (a.1, false) := if_pos (nil_le _)
theorem dat_succ (S : F) : dat (F.pt S 0 F.nil) = ⟨add (dat S).v0 o, add (dat S).v1 o, ((dat S).s.1, false)⟩ := by
  rw [dat_leaf]
  simp only [app, chd]
  rw [later_nil, show ∀ V, put V (ch 0 nil) (nil, true) = add V o from fun V => put_le (nil_le V)]
/-- The copies of a point against the point with one leaf more in it. -/
theorem copies (P : F) (j) (S : F) : RL (dat (F.pt P j (F.pt S 0 F.nil))) fun n => dat (rep P j S n) := by
  set a := dat P with ha
  set c := chd j (dat S) with hc
  set c' := chd j (dat (F.pt S 0 F.nil)) with hc'
  have gc' : GoodC c' := good_chd (good_dat _)
  have e0 : dat (rep P j S 0) = app a c := rfl
  have e1 : ∀ n, dat (rep P j S (n + 1)) = app (dat (rep P j S n)) c := fun _ => rfl
  have H1 : c.1 < c'.1 := by
    rw [hc, hc', dat_succ]
    cases j with
    | zero => exact ch_lt.2 (.inr ⟨rfl, lt_add _ _⟩)
    | succ j => exact ch_lt.2 (.inr ⟨rfl, lt_add _ _⟩)
  have H2 : ∀ g, Nc g → g < c'.1 → g ≤ c.1 := by
    rw [hc, hc', dat_succ]
    intro g _ h
    obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
    cases j with
    | zero =>
      rcases ch_lt.1 h with h | ⟨rfl, l⟩
      · exact absurd h (Nat.not_lt_zero _)
      · exact (le_of_lt_succ l).lt_or_eq.elim (fun h => (ch_lt.2 (.inr ⟨rfl, h⟩)).le) fun h => by rw [show X = _ from h]; rfl
    | succ j =>
      rcases ch_lt.1 h with h | ⟨rfl, l⟩
      · exact (ch_lt.2 (.inl h)).le
      · exact (le_of_lt_succ l).lt_or_eq.elim (fun h => (ch_lt.2 (.inr ⟨rfl, h⟩)).le) fun h => by rw [show X = _ from h]; rfl
  have H3 : c'.2 = (c.2.1, false) ∨ c'.2 = (add c.2.1 o, true) ∧ o < c'.1 := by
    rw [hc, hc', dat_succ]
    cases j with
    | zero => exact .inr ⟨rfl, ch_lt.2 (.inr ⟨rfl, (nil_le _).trans_lt (lt_add _ _)⟩)⟩
    | succ j => exact .inl rfl
  have H4 : c.2.1 ≤ c'.2.1 := by rcases H3 with h | ⟨h, _⟩ <;> rw [h]; exact (lt_add _ _).le
  -- the values of the copies
  have v1 : ∀ n, (dat (rep P j S n)).v1 = rp (add a.v1 c.1) c.1 n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [e1]; exact congrArg (add · c.1) ih
  have ks : ∀ n, c.2.1 ≤ (dat (rep P j S n)).v0 := fun n => by
    induction n with
    | zero => exact put_seen _ _ _
    | succ n ih => rw [e1]; exact ih.trans (lt_put _ _ _).le
  have v0 : ∀ n, (dat (rep P j S n)).v0 = rp (put a.v0 c.1 c.2) c.1 n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [e1]; exact (put_le (ks n)).trans (congrArg (add · c.1) ih)
  have s1 : ∀ n, (dat (rep P j S n)).s.1 = max a.s.1 c.2.1 := fun n => by
    induction n with
    | zero => exact later_fst _ _
    | succ n ih => rw [e1]; change (later _ _).1 = _; rw [later_fst, ih, max_assoc, max_self]
  have s2 : ∀ᶠ n in atTop, (dat (rep P j S n)).s.2 = false := by
    refine (eventually_gt_atTop 0).mono fun n hn => ?_
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [e1]; change (later _ _).2 = _
    unfold later; rw [if_pos (by rw [s1]; exact le_max_right _ _)]
  have nb : c'.2.2 = false ∨ ¬ Big c'.1 c'.2.1 := by
    rcases H3 with h | ⟨h, h'⟩ <;> rw [h]
    · exact .inl rfl
    · exact .inr fun b => absurd (b _ (mem_self _ _)) h'.not_ge
  change RL (app a c') _
  obtain ⟨B, hB, hV, hB'⟩ := put_form (V := a.v0) (e := c'.1) nb
  have hK : c.2.1 < add B c'.1 := hB ▸ H4.trans_lt (by
    rcases H3 with h | ⟨h, h'⟩
    · exact put_seen' _ _ (by rw [h])
    · rcases hB' with rfl | ⟨rfl, _⟩
      · rw [hB]
        refine lt_of_not_ge fun q => ?_
        rcases nb with n | n
        · rw [h] at n; exact absurd n (by simp)
        · have : put a.v0 c'.1 c'.2 = add c'.2.1 c'.1 := by unfold put; rw [if_neg q.not_gt, if_neg fun h => n h.2]
          rw [hB] at this; rw [this] at q; exact absurd (lt_add _ _) q.not_gt
      · rw [hB]; exact lt_add _ _)
  refine ⟨fun n => ?_, fun g hg l => ?_, fun n => ?_, fun g hg l => ?_, ?_⟩
  · rw [v1]
    change _ < add a.v1 c'.1
    induction n with
    | zero => exact add_mono_right H1
    | succ n ih => exact add_below ih H1
  · refine (rp_cof hg l H2).mono fun n h => ?_
    rw [v1]; exact h.trans_le (rp_mono (lt_add _ _).le _ _)
  · rw [v0]
    change _ < put a.v0 c'.1 c'.2
    rw [hB]
    induction n with
    | zero => exact put_down hV H1 hK
    | succ n ih => exact add_below ih H1
  · change g < put a.v0 c'.1 c'.2 at l
    rw [hB] at l
    obtain ⟨B', h1, h2⟩ : ∃ B', add B c'.1 = add B' c'.1 ∧ B' ≤ put a.v0 c.1 c.2 := by
      rcases hB' with rfl | ⟨rfl, _⟩
      · exact ⟨_, rfl, (lt_put _ _ _).le⟩
      · refine ⟨c.2.1, ?_, put_seen _ _ _⟩
        rcases H3 with h | ⟨h, h'⟩ <;> rw [h]
        exact add_add h'
    rw [h1] at l
    refine (rp_cof hg.1 l H2).mono fun n h => ?_
    rw [v0]; exact h.trans_le (rp_mono h2 _ _)
  · change M (later a.s c'.2) _
    rcases H3 with h | ⟨h, _⟩ <;> rw [h]
    · refine .inl ⟨?_, fun n => by rw [s1, later_fst], s2⟩
      unfold later; split_ifs <;> rfl
    · by_cases q : add c.2.1 o ≤ a.s.1
      · rw [show later a.s (add c.2.1 o, true) = (a.s.1, false) from if_pos q]
        exact .inl ⟨rfl, fun n => by rw [s1]; exact max_eq_left ((lt_add _ _).le.trans q), s2⟩
      · rw [show later a.s (add c.2.1 o, true) = (add c.2.1 o, true) from if_neg q]
        refine .inr ⟨rfl, fun n => by rw [s1]; exact max_lt (not_le.1 q) (lt_add _ _), fun g _ l => s2.mono fun n h => .inr ⟨?_, h⟩⟩
        rw [s1]; exact (le_of_lt_succ l).trans (le_max_right _ _)

/-! ## A leaf of kind 1 -/
def J3 (b : T) (m m' : T × Bool) : Prop :=
  m.2 = false ∧ (m'.1 = m.1 ∧ b ≤ m.1 ∧ (m'.2 = false ∨ m.1 = nil) ∨ m' = (b, true) ∧ m.1 < b)
structure JC (b : T) (c c' : Ch × (T × Bool)) : Prop where
  lt : c'.1 < c.1
  co : ∀ g, (∀ x, Gc x g → x < b) → g < c.1 → g < c'.1
  s : J3 b c.2 c'.2
structure JR (b : T) (d d' : D) : Prop where
  lt : d'.v1 < d.v1
  co : ∀ g, (∀ x, Gp x g → x < b) → g < d.v1 → g < d'.v1
  s : J3 b d.s d'.s
  lt0 : b < d.v0 → d'.v0 < d.v0
  co0 : ∀ g, (∀ x, Gp x g → x < b) → g < d.v0 → g < d'.v0
theorem jr_app {a b c c'} (h : JC b c c') : JR b (app a c) (app a c') := by
  have co : ∀ V g, (∀ x, Gp x g → x < b) → g < add V c.1 → g < add V c'.1 := fun V g hg l =>
    cof l fun x hx => h.co x fun y hy => hg y (gp_mem hx hy)
  obtain ⟨hs, hs'⟩ := h.s
  obtain ⟨B, hB, hV, hB'⟩ := put_form (V := a.v0) (e := c.1) (.inl hs)
  refine ⟨add_mono_right h.lt, co _, ?_, fun hb => ?_, fun g hg l => ?_⟩
  · refine ⟨by change (later _ _).2 = _; unfold later; split_ifs <;> [rfl; exact hs], ?_⟩
    change (later a.s c'.2).1 = (later a.s c.2).1 ∧ b ≤ (later a.s c.2).1 ∧ ((later a.s c'.2).2 = false ∨ (later a.s c.2).1 = nil) ∨
      later a.s c'.2 = (b, true) ∧ (later a.s c.2).1 < b
    rcases hs' with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left
      refine ⟨by rw [later_fst, later_fst, h1], by rw [later_fst]; exact h2.trans (le_max_right _ _), .inl ?_⟩
      unfold later; split_ifs with q
      · rfl
      · refine h3.resolve_right fun r => q ?_
        rw [h1, r]; exact nil_le _
    · by_cases q : b ≤ a.s.1
      · left
        rw [show later a.s c'.2 = (a.s.1, false) by rw [h1]; exact if_pos q, show later a.s c.2 = (a.s.1, false) from if_pos (h2.le.trans q)]
        exact ⟨rfl, q, .inl rfl⟩
      · right
        rw [show later a.s c'.2 = (b, true) by rw [h1]; exact if_neg q, later_fst]
        exact ⟨rfl, max_lt (not_le.1 q) h2⟩
  · change put _ _ _ < put _ _ _
    change b < put a.v0 c.1 c.2 at hb
    have h1 := put_seen' a.v0 c.1 hs
    rw [hB] at hb h1 ⊢
    refine put_down hV h.lt ?_
    rcases hs' with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    exacts [h1, hb]
  · change g < put _ _ _
    change g < put a.v0 c.1 c.2 at l
    rw [hB] at l
    refine (co B g hg l).trans_le ?_
    rcases hB' with rfl | ⟨rfl, q⟩
    · exact put_ge _ _ _
    · refine put_base' ?_ ((add_mono_right h.lt).le.trans q)
      rcases hs' with ⟨h1, _, h2⟩ | ⟨h1, h2⟩
      · refine .inr ⟨h1.ge, h2.resolve_right fun r => ?_⟩
        rw [r] at q; exact absurd ((nil_le _).trans_lt (lt_add _ _)) q.not_gt
      · rw [h1]; exact .inl h2
theorem jr_chd {b d d'} (h : JR b d d') (k) : JC b (chd (k + 1) d) (chd (k + 1) d') := by
  refine ⟨ch_lt.2 (.inr ⟨rfl, h.lt⟩), fun g hg l => ?_, h.s⟩
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
  rcases ch_lt.1 l with l | ⟨rfl, l'⟩
  · exact ch_lt.2 (.inl l)
  · exact ch_lt.2 (.inr ⟨rfl, h.co X (fun x hx => hg x (.inr ⟨one_ne_zero, hx⟩)) l'⟩)
theorem jr_chain {b} {A : Ctx} (hA : ∀ f ∈ A, 1 ≤ f.2) {X Y} (h : JR b (dat X) (dat Y)) : JR b (dat (plug A X)) (dat (plug A Y)) := by
  induction A generalizing X Y with
  | nil => exact h
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hA (P, k) (by simp); simp only at this; omega⟩
    exact ih (fun f hf => hA f (by simp [hf])) (jr_app (jr_chd h k))
theorem jr_base (S Z : F) : JR (dat Z).v0 (dat (F.pt S 1 F.nil)) (dat (F.pt S 0 Z)) := by
  refine jr_app ⟨ch_lt.2 (.inl one_pos), fun g hg l => ?_, rfl, ?_⟩
  · obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
    rcases ch_lt.1 l with l | ⟨rfl, l'⟩
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 l
      exact ch_lt.2 (.inr ⟨rfl, hg X (.inl ⟨rfl, rfl⟩)⟩)
    · exact absurd l' (not_lt_nil _)
  · change (dat Z).v0 = nil ∧ (dat Z).v0 ≤ nil ∧ (_ ∨ nil = nil) ∨ _ ∧ nil < (dat Z).v0
    rcases (nil_le (dat Z).v0).lt_or_eq with h | h
    · exact .inr ⟨rfl, h⟩
    · exact .inl ⟨h.symm, h.ge, .inr rfl⟩
/-- Without the leaf. -/
structure LR (d d' : D) : Prop where
  lt : d'.v1 < d.v1
  lt0 : d'.v0 < d.v0
  s : d.s.2 = false ∧ d'.s.1 = d.s.1
theorem lr_chain {A : Ctx} (hA : ∀ f ∈ A, 1 ≤ f.2) {X Y} (h : LR (dat X) (dat Y)) : LR (dat (plug A X)) (dat (plug A Y)) := by
  induction A generalizing X Y with
  | nil => exact h
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hA (P, k) (by simp); simp only at this; omega⟩
    refine ih (fun f hf => hA f (by simp [hf])) ⟨add_mono_right (ch_lt.2 (.inr ⟨rfl, h.lt⟩)), ?_, ?_, ?_⟩
    · change put _ _ _ < put _ _ _
      obtain ⟨B, hB, hV, _⟩ := put_form (V := (dat P).v0) (e := (chd (k + 1) (dat X)).1) (m := (dat X).s) (.inl h.s.1)
      have h1 := put_seen' (dat P).v0 (chd (k + 1) (dat X)).1 h.s.1
      change _ < put _ (chd (k + 1) (dat X)).1 (dat X).s
      rw [hB] at h1 ⊢
      exact put_down hV (ch_lt.2 (.inr ⟨rfl, h.lt⟩)) (h.s.2 ▸ h1)
    · change (later _ _).2 = _; unfold later; split_ifs <;> [rfl; exact h.s.1]
    · change (later _ _).1 = (later _ _).1
      rw [later_fst, later_fst]; exact congrArg _ h.s.2
theorem lr_base (S : F) : LR (dat (F.pt S 1 F.nil)) (dat S) := by
  rw [dat_leaf]
  exact ⟨lt_add _ _, lt_put _ _ _, by simp only [app, chd]; rw [later_nil]; exact ⟨rfl, rfl⟩⟩
theorem climbing {A : Ctx} (hA : ∀ f ∈ A, 1 ≤ f.2) (S : F) :
    (∀ n, (dat (plug A (it S 0 A n))).v0 < (dat (plug A (F.pt S 1 F.nil))).v0) ∧
    ∀ g, N0 g → g < (dat (plug A (F.pt S 1 F.nil))).v0 → ∀ᶠ n in atTop, g < (dat (plug A (it S 0 A n))).v0 := by
  set X := dat (plug A (F.pt S 1 F.nil))
  set b : ℕ → T := fun n => (dat (plug A (it S 0 A n))).v0 with hb
  have j : ∀ n, JR (b n) X (dat (plug A (it S 0 A (n + 1)))) := fun n => jr_chain hA (jr_base S (plug A (it S 0 A n)))
  have lt : ∀ n, b n < X.v0 := fun n => by
    induction n with
    | zero => exact (lr_chain hA (lr_base S)).lt0
    | succ n ih => exact (j n).lt0 ih
  have up : ∀ n, b n < b (n + 1) := fun n => (j n).co0 _ (good_dat _).h0.2 (lt n)
  have mono : StrictMono b := strictMono_nat_of_lt_succ up
  refine ⟨lt, fun g => ?_⟩
  induction hs : sz g using Nat.strong_induction_on generalizing g with
  | _ s ih =>
    intro hg l
    have := gp_ev (p := fun x n => x < b n) g fun x hx =>
      ih (sz x) (hs ▸ sz_part hx) x rfl (n0_part hg.1 hx) ((hg.2 x hx).trans l)
    obtain ⟨n, hn⟩ := this.exists
    refine (eventually_ge_atTop (n + 1)).mono fun k hk => ?_
    exact ((j n).co0 g hn l).trans_le (mono.monotone hk)

/-! ## The order of the ranks -/
open RoadFootWords (Z z_plug z_swap NI hi wd Same Called call bound)
open RoadFootReachCount (Kd)
theorem low_plug {A X} : Kd 1 (plug A X) → Kd 1 X := by
  induction A generalizing X with
  | nil => exact id
  | cons f A ih => exact fun h => (ih h).2.2
theorem bot_plug {A X} (h : Z (plug A X)) (hA : ∀ f ∈ A, 1 ≤ f.2) : A = [] := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
  · rfl
  · rw [List.concat_eq_append, plug_app] at h
    have := hA (P, k) (by simp)
    have := h.1
    simp only at *; omega
noncomputable def key (w : F) : T := (dat w).v1
theorem main {w u : F} (h : Step (Max Set.univ) w u) (hz : Z w) (hk : Kd 1 w) :
    key u < key w ∧ ∀ g, Nd g → g < key w → ∃ v, Step (Max Set.univ) w v ∧ g ≤ key v := by
  cases h with
  | top =>
    have e : key (F.pt u 0 F.nil) = add (key u) o := by rw [key, dat_succ]; rfl
    rw [e]
    exact ⟨lt_add _ _, fun g _ l => ⟨u, .top u, le_of_lt_succ l⟩⟩
  | zero P j B S k =>
    have r := climb (copies P j S) B
    refine ⟨r.lt1 k, fun g hg l => ?_⟩
    obtain ⟨n, h⟩ := (r.co1 g hg l).exists
    exact ⟨_, .zero P j B S n, h.le⟩
  | go A B S i k h =>
    have hi : i = 0 := by have := (low_plug hk).2.1; omega
    subst hi
    obtain ⟨hA, hB⟩ := h.2 trivial
    cases B with
    | nil =>
      rw [List.append_nil] at hz
      obtain rfl := bot_plug hz hA
      exact absurd hz.1 (by simp)
    | cons f B =>
      obtain ⟨Q, q⟩ := f
      obtain rfl : q = 0 := by have := hB _ _ rfl; simp only at this; omega
      obtain ⟨c1, c2⟩ := climbing hA S
      have r := climb (X := F.pt Q 0 (plug A (F.pt S 1 F.nil))) (X' := fun n => F.pt Q 0 (plug A (it S 0 A n)))
        (cl_rl (good_chd (good_dat _)) (cl_zero c1 c2)) B
      refine ⟨by simp only [key, plug_app]; exact r.lt1 k, fun g hg l => ?_⟩
      rw [key, plug_app] at l
      obtain ⟨n, h'⟩ := (r.co1 g hg l).exists
      exact ⟨plug (A ++ (Q, 0) :: B) (it S 0 A n), .go A ((Q, 0) :: B) S 0 n h, by rw [key, plug_app]; exact h'.le⟩
theorem z_step {w v : F} (h : Step (Max Set.univ) w v) (hz : Z w) : Z v := by
  cases h with
  | top => exact hz.2
  | zero P j B S k =>
    cases B with
    | nil =>
      have : j = 0 ∧ Z P := hz
      change Z (rep P j S k)
      induction k with
      | zero => exact this
      | succ k ih => exact ⟨this.1, ih⟩
    | cons f B => exact z_swap (C := f :: B) (by simp) hz
  | go A B S i k h =>
    refine z_swap ?_ hz
    intro e; rw [e] at hz; exact absurd hz.1 (by simp)
theorem ex_step {w : F} (h : w ≠ F.nil) : ∃ v, Step (Max Set.univ) w v := by
  obtain rfl | ⟨C, S, i, rfl⟩ := RoadFootWords.last w
  · exact absurd rfl h
  · exact ⟨_, rem C S i⟩
theorem le_rank {w} (hz : Z w) (hk : Kd 1 w) : ∀ {w'}, Z w' → Kd 1 w' → key w ≤ key w' → (ends w).rank ≤ (ends w').rank := by
  generalize ha : ends w = a
  clear ha
  induction a with
  | intro w a ih =>
    intro w' hz' hk' h
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
    have l := (main s hz hk).1.trans_le h
    have ne : w' ≠ F.nil := by rintro rfl; exact not_lt_nil _ l
    obtain ⟨u, su⟩ := ex_step ne
    obtain ⟨v', s', l'⟩ := (main su hz' hk').2 _ (good_dat v).h1 l
    exact (ih v s (z_step s hz) (RoadFootRankNest.kd_step s hk) (z_step s' hz') (RoadFootRankNest.kd_step s' hk') l').trans_lt
      (Acc.rank_lt_of_rel (ends w') s')
/-- **The order of the ranks.** Forests with kinds 0 and 1, the points of the lowest row of kind 0, no bound on the reach. The ranks are ordered as the
normal forms `key`: child by child from the left, kind first, then contents, a beginning is smaller. -/
theorem rank_le_iff {w w'} (hz : Z w) (hk : Kd 1 w) (hz' : Z w') (hk' : Kd 1 w') : (ends w).rank ≤ (ends w').rank ↔ key w ≤ key w' := by
  refine ⟨fun h => ?_, le_rank hz hk hz' hk'⟩
  by_contra c
  have c := not_le.1 c
  have ne : w ≠ F.nil := by rintro rfl; exact not_lt_nil _ c
  obtain ⟨u, su⟩ := ex_step ne
  obtain ⟨v, s, l⟩ := (main su hz hk).2 _ (good_dat w').h1 c
  exact absurd ((le_rank hz' hk' (z_step s hz) (RoadFootRankNest.kd_step s hk) l).trans_lt (Acc.rank_lt_of_rel (ends w) s)) h.not_gt
theorem rank_eq_iff {w w'} (hz : Z w) (hk : Kd 1 w) (hz' : Z w') (hk' : Kd 1 w') : (ends w).rank = (ends w').rank ↔ key w = key w' := by
  rw [le_antisymm_iff, le_antisymm_iff, rank_le_iff hz hk hz' hk', rank_le_iff hz' hk' hz hk]

/-! ## Words -/
theorem same_step : Dn (Bd (bound fun _ => none)) = Dn (Max Set.univ) := by
  have h : ∀ i A B, Bd (bound fun _ => none) (i + 1) A B ↔ Max Set.univ (i + 1) A B := fun i A B => by
    rw [bd_max (I := {i | 0 < i}) (fun i hi => ?_) (fun i hi => ?_)]
    · simp [RoadFootReachMono.Max]
    · obtain rfl : i = 0 := by simpa using hi
      rfl
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hi)
      rfl
  funext v w
  refine propext ⟨fun s => ?_, fun s => ?_⟩ <;> cases s with
  | top => exact .top _
  | zero P j B S k => exact .zero P j B S k
  | go A B S i k q => exact .go A B S i k (by first | exact (h i A B).1 q | exact (h i A B).2 q)
/-- Every word that begins with 0 is the word of a forest of the form asked for. -/
theorem ex_forest (l : List ℕ) : ∃ X, Same (0 :: l) X := by
  have put : ∀ X b a, X ≠ F.nil → b ≤ a → NI X → ∃ Y, NI Y ∧ wd b Y = wd b X ++ [a] ∧ (∀ k, hi k X → k ≤ a - b → hi k Y) ∧ (b = 0 → Z X → Z Y) := by
    intro X
    induction X with
    | nil => exact fun _ _ h => absurd rfl h
    | pt S k X _ ih =>
      intro b a _ hb hn
      rcases Nat.lt_or_ge (b + k) a with q | q
      · by_cases hX : X = F.nil
        · subst hX
          refine ⟨F.pt S k (F.pt F.nil (a - (b + k + 1)) F.nil), ⟨hn.1, hn.2.1, trivial, trivial, trivial⟩, ?_, fun _ h _ => h, fun _ h => h⟩
          simp only [wd, List.append_assoc, List.cons_append, List.nil_append]; congr 3; omega
        · obtain ⟨Y, h1, h2, _⟩ := ih (b + k + 1) a hX (by omega) hn.2.2
          exact ⟨F.pt S k Y, ⟨hn.1, hn.2.1, h1⟩, by simp only [wd, h2, List.append_assoc, List.cons_append], fun _ h _ => h, fun _ h => h⟩
      · refine ⟨F.pt (F.pt S k X) (a - b) F.nil, ⟨hn, by change a - b ≤ k; omega, trivial⟩, ?_, fun _ _ h => h, fun h0 hz => ⟨?_, hz⟩⟩
        · simp only [wd, List.append_assoc, List.cons_append]; congr 4; omega
        · have := hz.1; omega
  induction l using List.reverseRecOn with
  | nil => exact ⟨F.pt F.nil 0 F.nil, rfl, ⟨trivial, trivial, trivial⟩, rfl, trivial⟩
  | append_singleton l a ih =>
    obtain ⟨X, h1, h2, h3⟩ := ih
    obtain ⟨Y, a1, a2, _, a4⟩ := put X 0 a (by rintro rfl; cases h1) (Nat.zero_le _) h2
    exact ⟨Y, by rw [a2, ← h1]; rfl, a1, a4 rfl h3⟩
/-- All runs from a word that begins with 0 end. -/
theorem ends_word (l : List ℕ) : Acc (Called fun _ => none) (0 :: l) := by
  obtain ⟨X, h⟩ := ex_forest l
  exact (RoadFootWords.to_forest h (RoadFootReachEnds.ends_bd _ _)).1
theorem word_rank {w X} (h : Same w X) (a : Acc (Called fun _ => none) w) : a.rank = (ends X).rank := by
  have e : (RoadFootReachEnds.ends_bd (bound fun _ => none) X).rank = (ends X).rank := by
    have : ∀ r : F → F → Prop, r = Dn (Max Set.univ) → ∀ b : Acc r X, b.rank = (ends X).rank := by rintro _ rfl b; rfl
    exact this _ same_step _
  rw [← e]
  exact le_antisymm (RoadFootWords.to_forest h _).2 (RoadFootWords.to_word h a).2
/-- **The same for words** (`RoadFootWords.call` without limits). `Kd 1 X`: all jumps are at most 2. By `ex_forest` every word that begins with 0
has such an `X`. -/
theorem word_le_iff {w w' X X'} (h : Same w X) (h' : Same w' X') (hk : Kd 1 X) (hk' : Kd 1 X') (a : Acc (Called fun _ => none) w)
    (a' : Acc (Called fun _ => none) w') : a.rank ≤ a'.rank ↔ key X ≤ key X' := by
  rw [word_rank h a, word_rank h' a', rank_le_iff h.2.2 hk h'.2.2 hk']

#print axioms rank_le_iff
#print axioms word_le_iff
#print axioms ex_forest
end LogicUnity.CrossRepo.RoadFootRowOrder
