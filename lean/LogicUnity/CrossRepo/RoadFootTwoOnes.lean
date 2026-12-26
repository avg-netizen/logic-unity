import LogicUnity.CrossRepo.RoadFootBoundTable

/-!
# The table is exact for every list of bounds

`table_all`: one row, changed at the end, any list of bounds (numbers or none). The size of the word 0 (t + 2) is the value that `RoadFootBoundTable.st` reads off the list from left to
right. `table_words_all`: the same for plain words. New against `RoadFootBoundTable.table`: finite bounds from 2 on with two or more bounds 1 behind them, first (2, 1, 1), start 0 5
(`two_one_one`).

The way: `RoadFootOnesLow` draws a word without bounds as a word with bounds (`Im`): low kinds, then kinds with the bound 1 or 0 that stand for terms of the exponent.
`RoadFootTwoOne` compares words by an order in which behind each point stands one more, and the contents of points of kind ≤ lam may stand above new points. Here the two are joined:
a word w' stands above the picture v of u, in the order `E`, where moreover a point may be raised to a greater kind, past no kind with a bound from 2 on (`Rz`). `step`: each call of u without
bounds is answered from w' with the bounds.
* A raised leaf can be lowered again, so raising does no harm.
* A leaf with the bound 1 that stands directly in a low point may pass a point that was put between; the copies are then nested as they should be, with points between and raised kinds.
* A leaf with the bound 1 that has to pass a point stands directly in a point of kind > lam, and there nothing is ever put between (`ans_one`). This holds only for pictures, not for all words
  with the bounds (none, 1, 1); that is why the picture is needed inside the order.
`comp`: the order without the further points may be put in front.
-/

namespace LogicUnity.CrossRepo.RoadFootTwoOnes
open Relation RoadFootReachMono RoadFootReachMono.F
open RoadFootReachCount (ex_bd)
open RoadFootTwoEnough (some_leaf lk dl lk_plug dl_plug le_of_lt)
open RoadFootReachEnds

/-! ## The order -/
/-- A kind may be raised, but past no kind in I (the kinds in I are those whose leaves pass at least two points). -/
def Rz (I : Set ℕ) (k k' : ℕ) : Prop := k ≤ k' ∧ ∀ i ∈ I, i ≤ k' → i ≤ k
theorem Rz.refl {I : Set ℕ} (k) : Rz I k k := ⟨le_rfl, fun _ _ h => h⟩
/-- `E I lam none X X'`: `X'` comes from `X` by inserting points, and **behind each point of `X` there stands in `X'` one more point of the
same kind**, with any contents. `E I lam (some q) X X'`, for contents of a point of kind `q`: moreover all of it may stand above new points
of kind at least `q`, also with one more point behind. -/
inductive E (I : Set ℕ) (lam : ℕ) : Option ℕ → F → F → Prop
  | bot (X) : E I lam none nil X
  | ins {o S S'} (k V) : E I lam o S S' → E I lam o S (pt S' k V)
  | pt {S S' k k' Z Z'} (V) : Rz I k k' → E I lam none S S' → E I lam (some k) Z Z' → E I lam none (pt S k Z) (pt (pt S' k' Z') k' V)
  | of {X X'} (q) : E I lam none X X' → E I lam (some q) X X'
  | wrap {q p X X'} (T V) : q ≤ p ∧ q ≤ lam → E I lam (some q) X X' → E I lam (some q) X (pt (pt T p X') p V)
variable {I : Set ℕ} {lam : ℕ}
theorem E.down {o X X'} (h : E I lam o X X') : ∀ {q q'}, o = some q → q' ≤ q → E I lam (some q') X X' := by
  induction h with
  | bot X => intro _ _ h; cases h
  | ins k V _ ih => intro _ _ h l; exact .ins k V (ih h l)
  | pt => intro _ _ h; cases h
  | of q h _ => intro _ q' _ _; exact .of q' h
  | wrap T V hp _ ih => intro _ _ h l; cases h; exact .wrap T V ⟨l.trans hp.1, l.trans hp.2⟩ (ih rfl l)
theorem E.low {o X X'} (h : E I lam o X X') : ∀ {A S i Y}, X = plug A (F.pt S i Y) → E I lam o (plug A S) X' := by
  induction h with
  | bot X =>
    intro A S i Y h
    have := congrArg dl h; rw [dl_plug] at this; simp [dl] at this
  | ins k V _ ih => intro _ _ _ _ h; exact .ins k V (ih h)
  | @pt S0 S0' k k' Z Z' V hk h1 h2 _ ih =>
    intro A S i Y h
    rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, l⟩, rfl⟩
    · cases h; exact .ins _ _ (.ins _ _ h1)
    · rw [List.concat_eq_append, plug_app] at h ⊢
      cases h; exact .pt V hk h1 (ih rfl)
  | of q _ ih => intro _ _ _ _ h; exact .of q (ih h)
  | wrap T V hp _ ih => intro _ _ _ _ h; exact .wrap T V hp (ih h)

def ike (q : ℕ) : Ctx → ℕ | [] => q | (_, k) :: _ => k
/-- Contexts side by side. -/
inductive CE (I : Set ℕ) (lam q : ℕ) : Ctx → Ctx → Prop
  | nil : CE I lam q [] []
  | same {C C' P P' k k'} : Rz I k k' → CE I lam q C C' → E I lam none P P' → CE I lam q ((P, k) :: C) ((P', k') :: C')
  | wrap {C C' p} (T) : CE I lam q C C' → ike q C ≤ p ∧ ike q C ≤ lam → CE I lam q C ((T, p) :: C')
theorem CE.wraps {q A} (hq : q ≤ lam) (h : ∀ f ∈ A, q ≤ f.2) : CE I lam q [] A := by
  induction A with
  | nil => exact .nil
  | cons f A ih => exact .wrap f.1 (ih fun g hg => h g (by simp [hg])) ⟨h f (by simp), hq⟩
theorem CE.rebase {q q' A A'} (h : CE I lam q A A') (hq : q' ≤ lam) (h' : ∀ f ∈ A', q' ≤ f.2) : CE I lam q' A A' := by
  induction h with
  | nil => exact .nil
  | same hk _ hP ih => exact .same hk (ih fun g hg => h' g (by simp [hg])) hP
  | @wrap C C' p T _ hp ih =>
    refine .wrap T (ih fun g hg => h' g (by simp [hg])) ?_
    cases C with
    | nil => exact ⟨h' (T, p) (by simp), hq⟩
    | cons f C => exact hp
theorem CE.grow {q A P a A'} (h : CE I lam q A ((P, a) :: A')) (k V) : CE I lam q A ((pt P k V, a) :: A') := by
  cases h with
  | same hk c hP => exact .same hk c (.ins k V hP)
  | wrap T c hp => exact .wrap _ c hp

section red
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem dup (P k C X) : plug ((P, k) :: C) (pt X 0 nil) ⟶* plug C (pt (pt (pt P k X) k X) 0 nil) :=
  ((ReflTransGen.single (.zero P k C X 2)).trans (erase' (ex_bd m) _ _ _ _)).trans (lower (ex_bd m) _ _ (Nat.zero_le _))
theorem spare (C X k N l N') : plug C (pt X k (pt N l N')) ⟶* plug C (pt (pt X k nil) 0 nil) :=
  ((some_leaf ((X, k) :: C) N l N').tail (.zero X k C nil 1)).trans (lower (ex_bd m) _ _ (Nat.zero_le _))
theorem cut (C X k V) : plug C (pt X k V) ⟶* plug C X := (erase' (ex_bd m) _ _ _ _).tail (rem' (ex_bd m) _ _ _)
/-- One spare leaf inside restores all that was lost behind the points of the way. -/
theorem out {q A A'} (h : CE I lam q A A') : ∀ {X X'} (D), E I lam (some (ike q A)) X X' →
    ∃ V, (plug (A' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E I lam (some q) (plug A X) V := by
  induction h with
  | nil => exact fun {X X'} D h => ⟨X', .refl, h⟩
  | @same C C' P P' k k' hk _ hP ih =>
    intro X X' D h
    obtain ⟨V, r, e⟩ := ih D (X := pt P k X) (.of _ (.pt X' hk hP h))
    exact ⟨V, (dup P' k' (C' ++ D) X').trans r, e⟩
  | @wrap C C' p T _ hp ih =>
    intro X X' D h
    obtain ⟨V, r, e⟩ := ih D (.wrap T X' hp h)
    exact ⟨V, (dup T p (C' ++ D) X').trans r, e⟩
theorem pl {o W X'} (h : E I lam o W X') : ∀ {P k X q C C'}, W = pt P k X → CE I lam q C C' → (o = none ∨ o = some (ike q C)) →
    ∃ C'' P' k' Z', (plug C' X' ⟶* plug C'' (pt P' k' Z')) ∧ Rz I k k' ∧ CE I lam q C C'' ∧ E I lam none P P' ∧ E I lam (some k) X Z' := by
  induction h with
  | bot => intro _ _ _ _ _ _ h; cases h
  | ins k V _ ih =>
    intro _ _ _ _ _ C' h c o
    obtain ⟨C'', P', k', Z', r, rest⟩ := ih h c o
    exact ⟨C'', P', k', Z', (cut _ _ _ _).trans r, rest⟩
  | pt V hk h1 h2 => intro _ _ _ _ _ C' h c _; cases h; exact ⟨C', _, _, _, cut _ _ _ _, hk, c, h1, h2⟩
  | of q _ ih => intro _ _ _ _ _ _ h c _; exact ih h c (.inl rfl)
  | @wrap q p X X' T V hp _ ih =>
    intro _ _ _ _ _ C' h c o
    rcases o with o | o
    · cases o
    · obtain ⟨C'', P', k', Z', r, rest⟩ := ih h (C' := (T, p) :: C') (.wrap T c (by cases o; exact hp)) (.inr o)
      exact ⟨C'', P', k', Z', (cut _ _ _ _).trans r, rest⟩
theorem dec {q} (C) : ∀ {Y W}, E I lam (some q) (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CE I lam q C C' ∧ E I lam (some (ike q C)) Y Y' ∧
    Rz I (ike q C) (ike q C') := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, .refl, .nil, h, .refl _⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, r, c, e, _⟩ := ih h
    obtain ⟨C'', P', k', X', r', hk, c', eP, eX⟩ := pl e rfl c (.inr rfl)
    exact ⟨(P', k') :: C'', X', r.trans r', .same hk c' eP, eX, hk⟩

/-! ## Bringing up a part of the ground -/
variable {i j : ℕ} (hil : i < lam) (hm : 2 ≤ m (i + 1)) (hj : Rz I j i)
include hil hm hj
theorem diag {P a R b M C z Y} (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hY : E I lam (some j) Y M) :
    ∃ U, (plug ((P, a) :: (pt R b M, b) :: C) (pt z (i + 1) nil) ⟶*
      plug ((P, a) :: (pt R b M, b) :: C) (pt (pt (pt z i U) i U) 0 nil)) ∧ E I lam (some j) Y U := by
  obtain ⟨A, B, e, h⟩ := ex_bd m (i + 1) ((P, a) :: (pt R b M, b) :: C)
  obtain ⟨A2, rfl, rfl⟩ : ∃ A2, A = (P, a) :: (pt R b M, b) :: A2 ∧ C = A2 ++ B := by
    match A, e with
    | [], e =>
      have := h.2.2 _ _ e.symm ha
      rw [← this] at hm; simp at hm
    | [f], e =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      have := h.2.2 _ _ e.2.symm hb
      rw [← this] at hm; simp only [List.length_cons, List.length_nil] at hm
      exact absurd (by exact_mod_cast hm : 2 ≤ 1) (by omega)
    | f :: g :: A, e =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ⟨A, by rw [e.1, e.2.1], e.2.2⟩
  obtain ⟨U, r, eU⟩ := out (m := m) (CE.wraps (q := j) (A := A2) (hj.1.trans hil.le) fun f hf => (hj.1.trans (Nat.le_succ i)).trans (h.1 f (by simp [hf])))
    ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B)) (X := Y) (X' := pt (pt R b M) b nil) (.wrap R nil ⟨by change j ≤ b; have := hj.1; omega, hj.1.trans hil.le⟩ hY)
  refine ⟨U, ?_, eU⟩
  have r1 := Step.go (Ok := Bd m) ((P, a) :: (pt R b M, b) :: A2) B z i 1 h
  refine (ReflTransGen.single r1).trans ?_
  have r2 := spare (m := m) (A2 ++ ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B))) (pt R b M) b P a z
  rw [plug_app] at r2
  exact (r2.trans r).trans (dup _ _ _ _)
def Ext : F → F → Prop := ReflTransGen fun a b => ∃ k V, b = pt a k V
omit hil hm hj in
theorem Ext.e {S P P'} (h : Ext P P') (e : E I lam none S P) : E I lam none S P' := by
  induction h with
  | refl => exact e
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact .ins k V ih
omit hil hm hj in
theorem CE.ext {q A P a A' P2} (h : CE I lam q A ((P, a) :: A')) (x : Ext P P2) : CE I lam q A ((P2, a) :: A') := by
  induction x with
  | refl => exact h
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact ih.grow k V
/-- What is reached at a last leaf of kind `i + 1` far up, from a place where `Y` stands two points below. -/
def Brings (I : Set ℕ) (lam : ℕ) (m : ℕ → ℕ∞) (i j : ℕ) (X1 : F) (o : Option ℕ) (G : F → F) : Prop :=
  ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E I lam (some j) Y M → ∃ P2 X2, Ext P P2 ∧
    ReflTransGen (Step (Bd m)) (plug ((P, a) :: (pt R b M, b) :: C) X1) (plug ((P2, a) :: (pt R b M, b) :: C) (pt X2 0 nil)) ∧
    E I lam o (G Y) X2
/-- From a point with something behind it to its contents. -/
theorem deeper {κ X1 T p V G} (hp : i + 1 ≤ p) (ih : Brings I lam m i j X1 (some κ) G) :
    ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E I lam (some j) Y M → ∃ P2 T2 X2, Ext P P2 ∧ Ext T T2 ∧
      (plug ((P, a) :: (pt R b M, b) :: C) (pt (pt T p X1) p V) ⟶*
        plug ((P2, a) :: (pt R b M, b) :: C) (pt (pt (pt T2 p X2) p X2) 0 nil)) ∧ E I lam (some κ) (G Y) X2 := by
  intro P a R b M Y C ha hb hY
  obtain ⟨U, r, eU⟩ := diag hil hm hj (P := P) (R := R) (C := C) (z := pt T p X1) ha hb hY
  obtain ⟨T2, X2, x, r', e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := pt (pt (pt T p X1) i U) i U) ((pt R b M, b) :: C) hp ha
    (.wrap _ _ ⟨hj.1, hj.1.trans hil.le⟩ eU)
  refine ⟨pt P a (pt (pt (pt T p X1) i U) i U), T2, X2, .single ⟨_, _, rfl⟩, x, ?_, e⟩
  refine (erase' (ex_bd m) _ _ _ _).trans ((lower (ex_bd m) _ _ hp).trans (r.trans ?_))
  refine (ReflTransGen.single (.zero P a ((pt R b M, b) :: C) (pt (pt (pt T p X1) i U) i U) 1)).trans ?_
  refine (cut ((pt P a (pt (pt (pt T p X1) i U) i U), a) :: (pt R b M, b) :: C) _ _ _).trans ((cut _ _ _ _).trans (r'.trans ?_))
  exact dup _ _ _ _
/-- A last leaf of kind `i + 1`, however far up, is replaced by a point of kind `j` with `Y` in it, if `Y` stands two points below. -/
theorem claim {o X X'} (h : E I lam o X X') : ∀ {A S}, X = plug A (pt S (i + 1) nil) → (∀ f ∈ A, i + 1 ≤ f.2) →
    (∀ κ, o = some κ → i + 1 ≤ κ) → Brings I lam m i j X' o (fun Y => plug A (pt S j Y)) := by
  induction h with
  | bot X =>
    intro A S h
    have := congrArg dl h; rw [dl_plug] at this; simp [dl] at this
  | ins k V _ ih =>
    intro A S h hA ho P a R b M Y C ha hb hY
    obtain ⟨P2, X2, x, r, e⟩ := ih h hA ho (P := P) (R := R) C ha hb hY
    exact ⟨P2, X2, x, (cut _ _ _ _).trans r, e⟩
  | @pt S0 S0' k k' Z Z' V hk h1 h2 _ ih =>
    intro A S h hA _ P a R b M Y C ha hb hY
    rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P0, l⟩, rfl⟩
    · cases h
      obtain ⟨U, r, eU⟩ := diag hil hm hj (P := P) (R := R) (C := C) (z := S0') ha hb hY
      exact ⟨P, _, .refl, (((cut _ _ _ _).trans (erase' (ex_bd m) _ _ _ _)).trans (lower (ex_bd m) _ _ hk.1)).trans r, .pt U hj h1 eU⟩
    · rw [List.concat_eq_append] at hA
      rw [List.concat_eq_append, plug_app] at h
      cases h
      have hl : i + 1 ≤ k := hA (S0, k) (by simp)
      obtain ⟨P2, T2, X2, x, x', r, e⟩ := deeper hil hm hj (V := V) (T := S0') (hl.trans hk.1)
        (ih rfl (fun f hf => hA f (by simp [hf])) (fun κ hκ => by cases hκ; exact hl)) (P := P) (R := R) C ha hb hY
      refine ⟨P2, _, x, r, ?_⟩
      simp only [List.concat_eq_append, plug_app]
      exact .pt X2 hk (x'.e h1) e
  | of q _ ih =>
    intro A S h hA _ P a R b M Y C ha hb hY
    obtain ⟨P2, X2, x, r, e⟩ := ih h hA (fun _ h => by cases h) (P := P) (R := R) C ha hb hY
    exact ⟨P2, X2, x, r, .of q e⟩
  | @wrap q p X X' T V hp h2 ih =>
    intro A S h hA ho P a R b M Y C ha hb hY
    obtain ⟨P2, T2, X2, x, _, r, e⟩ := deeper hil hm hj (V := V) (T := T) ((ho q rfl).trans hp.1) (ih h hA ho) (P := P) (R := R) C ha hb hY
    exact ⟨P2, _, x, r, .wrap T2 X2 hp e⟩
end red

section way
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem plug_pt (A N l N') : ∃ N1 l1 N2, plug A (pt N l N') = pt N1 l1 N2 := by
  induction A generalizing N l N' with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons f A ih => exact ih _ _ _
/-- The leaf reaches the ground of its call itself. -/
theorem short {S S' i j A A'} (hS : E I lam none S S') (hj : Rz I j i) (h : CE I lam j A A') : ∀ k D q, CE I lam q A A' →
    ∃ V, (plug (A' ++ D) (it S' i A' (k + 2)) ⟶* plug D (pt V 0 nil)) ∧ E I lam (some q) (plug A (it S j A k)) V := by
  intro k
  induction k with
  | zero =>
    intro D q hq
    obtain ⟨V, r, e⟩ := out (m := m) hq D (X := S) (X' := pt S' i nil) (.of _ (.ins _ _ hS))
    obtain ⟨N1, l1, N2, hN⟩ := plug_pt A' S' i (plug A' S')
    refine ⟨V, ReflTransGen.trans ?_ r, e⟩
    change plug (A' ++ D) (pt S' i (plug A' (pt S' i (plug A' S')))) ⟶* _
    rw [hN]; exact spare _ _ _ _ _ _
  | succ k ih =>
    intro D q hq
    obtain ⟨U, r, e⟩ := ih ((S', i) :: (A' ++ D)) j h
    obtain ⟨V, r', e'⟩ := out (m := m) hq D (X := it S j A (k + 1)) (.of _ (.pt U hj hS e))
    refine ⟨V, ReflTransGen.trans ?_ r', e'⟩
    rw [plug_app] at r
    exact r.trans (dup _ _ _ _)
variable {i j : ℕ}
def wk (H : F → F) (A2 : Ctx) (Q : F) : ℕ → F | 0 => Q | k + 1 => H (plug A2 (wk H A2 Q k))
/-- The leaf is too far up; the point behind a point on its way does the work. -/
theorem long (hil : i < lam) (hj : Rz I j i) {A2 P a R b T p X1 κ} {G H : F → F} {Q q0} (hc : CE I lam q0 A2 [(P, a), (R, b)]) (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hp : i + 1 ≤ p)
    (ih : Brings I lam m i j X1 (some κ) G)
    (hG : ∀ Y T2 X2, Ext T T2 → E I lam (some κ) (G Y) X2 → ∀ q ≤ i + 1, E I lam (some (ike q A2)) (H Y) (pt (pt T2 p X2) p X2))
    (hQ : ∀ o V, E I lam o (plug A2 (H nil)) V → E I lam o (plug A2 Q) V) :
    ∀ k D q, q ≤ i + 1 → ∃ V, (plug ([(P, a), (R, b)] ++ D) (it (pt T p X1) i [(P, a), (R, b)] (k + 2)) ⟶* plug D (pt V 0 nil)) ∧
      E I lam (some q) (plug A2 (wk H A2 Q k)) V := by
  have core : ∀ D q Y M, q ≤ i + 1 → E I lam (some j) Y M → (∀ C, plug C M ⟶* plug C (pt T p X1)) →
      ∃ V, (plug ([(P, a), (R, b)] ++ D) (pt M 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E I lam (some q) (plug A2 (H Y)) V := by
    intro D q Y M hq hY hM
    obtain ⟨T2, X2, x, r, e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := M) ((R, b) :: D) hp ha hY
    have hc' : CE I lam q A2 [(pt P a M, a), (R, b)] := (hc.rebase (q' := q) (by omega) (by
      intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp only <;> omega)).grow a M
    obtain ⟨V, r', e'⟩ := out (m := m) hc' D (hG Y T2 X2 x e q hq)
    refine ⟨V, ?_, e'⟩
    refine ReflTransGen.trans ?_ r'
    refine (ReflTransGen.single (.zero P a ((R, b) :: D) M 1)).trans ((hM ((pt P a M, a) :: (R, b) :: D)).trans (r.trans ?_))
    exact dup _ _ _ _
  intro k
  induction k with
  | zero =>
    intro D q hq
    obtain ⟨V, r, e⟩ := core D q nil (pt (pt T p X1) i nil) hq (.of _ (.bot _)) fun C => .single (rem' (ex_bd m) _ _ _)
    exact ⟨V, (spare _ _ _ _ _ _).trans r, hQ _ _ e⟩
  | succ k ih' =>
    intro D q hq
    obtain ⟨U, r, e⟩ := ih' ((pt T p X1, i) :: ([(P, a), (R, b)] ++ D)) j (hj.1.trans (Nat.le_succ i))
    obtain ⟨V, r', e'⟩ := core D q _ (pt (pt (pt T p X1) i U) i U) hq (.wrap _ _ ⟨hj.1, hj.1.trans hil.le⟩ e) fun C => (cut _ _ _ _).trans (cut _ _ _ _)
    exact ⟨V, (r.trans (dup _ _ _ _)).trans r', e'⟩
theorem it_rec (A1 A2 S i) : ∀ k, plug (A1 ++ A2) (it S i (A1 ++ A2) k) =
    plug A2 (wk (fun Y => plug A1 (pt S i Y)) A2 (plug A1 S) k) := by
  intro k
  induction k with
  | zero => rw [it, plug_app, wk]
  | succ k ih => rw [it, ih, plug_app, wk]
/-- Points of too small a kind that were inserted are taken as new ground. -/
theorem settle (hil : i < lam) {o X X'} (h : E I lam o X X') : ∀ {q}, o = some q → E I lam (some (i + 1)) X X' ∨
    ∃ W X2, (∀ D, plug D X' ⟶* plug (W ++ D) X2) ∧ CE I lam q [] W ∧ (∀ D, ike 0 (W ++ D) ≤ i) ∧ E I lam (some (i + 1)) X X2 := by
  induction h with
  | bot => intro _ h; cases h
  | ins k V _ ih =>
    intro _ o
    rcases ih o with h | ⟨W, X2, r, rest⟩
    · exact .inl (.ins k V h)
    · exact .inr ⟨W, X2, fun D => (cut _ _ _ _).trans (r D), rest⟩
  | pt => intro _ h; cases h
  | of q h _ => intro _ _; exact .inl (.of _ h)
  | @wrap q p X X' T V hp h ih =>
    intro _ o; cases o
    rcases ih rfl with h1 | ⟨W, X2, r, c, l, e⟩
    · by_cases hpi : i + 1 ≤ p
      · exact .inl (.wrap T V ⟨hpi, hil⟩ h1)
      · exact .inr ⟨[(T, p)], X', fun D => cut _ _ _ _, .wrap T .nil hp, fun D => by change p ≤ i; omega, h1⟩
    · refine .inr ⟨W ++ [(T, p)], X2, fun D => (cut _ _ _ _).trans ?_, ?_, fun D => ?_, e⟩
      · rw [List.append_assoc]; exact r ((T, p) :: D)
      · have : ∀ {A W}, CE I lam q A W → A = [] → CE I lam q [] (W ++ [(T, p)]) := by
          intro A W c
          induction c with
          | nil => intro _; exact .wrap T .nil hp
          | same => intro h; cases h
          | wrap T' _ h' ih => intro h; subst h; exact .wrap T' (ih rfl) h'
        exact this c rfl
      · rw [List.append_assoc]; exact l _
/-- **One call of kind `i + 1` is answered.** -/
theorem run (hil : i < lam) (hm : 2 ≤ m (i + 1)) (hj : Rz I j i) {o X X'} (h : E I lam o X X') : ∀ {A1 S}, X = plug A1 (pt S (i + 1) nil) → (∀ f ∈ A1, i + 1 ≤ f.2) →
    ∀ A2 A' D k, CE I lam (i + 1) A2 A' → (o = none ∨ o = some (ike (i + 1) A2)) → (∀ f ∈ A2, i + 1 ≤ f.2) → (∀ f ∈ A', i + 1 ≤ f.2) →
    A'.length ≤ 2 → ike 0 D ≤ i →
    ∃ V, (plug (A' ++ D) X' ⟶* plug D (pt V 0 nil)) ∧ E I lam (some (i + 1)) (plug (A1 ++ A2) (it S j (A1 ++ A2) k)) V := by
  have bd : ∀ {A' D : Ctx}, (∀ f ∈ A', i + 1 ≤ f.2) → A'.length ≤ 2 → ike 0 D ≤ i → Bd m (i + 1) A' D := by
    intro A' D h1 h2 h3
    refine ⟨h1, le_trans (by exact_mod_cast h2) hm, fun f B' e k => ?_⟩
    subst e; change f.2 ≤ i at h3; omega
  have ike1 : ∀ {A2 : Ctx}, (∀ f ∈ A2, i + 1 ≤ f.2) → i + 1 ≤ ike (i + 1) A2 := by
    intro A2 h; cases A2 with
    | nil => exact le_rfl
    | cons f _ => exact h f (by simp)
  have two : ∀ {A' : Ctx} (p : ℕ), A'.length ≤ 2 → ¬ A'.length + 1 ≤ 2 → ∃ P a R b, A' = [(P, a), (R, b)] := by
    intro A' _ h1 h2
    match A', h1, h2 with
    | [(P, a), (R, b)], _, _ => exact ⟨P, a, R, b, rfl⟩
    | [], _, h => simp at h
    | [_], _, h => simp at h
    | _ :: _ :: _ :: _, h, _ => simp at h
  have ikeq : ∀ {A2 : Ctx} {q}, q ≤ i + 1 → ike q A2 ≤ ike (i + 1) A2 := by
    intro A2 q h; cases A2 with
    | nil => exact h
    | cons f _ => exact le_rfl
  -- the long way, from a point with something behind it
  have far : ∀ {A1 S A2 A' D T p V X1 κ A1'} (k : ℕ), CE I lam (i + 1) A2 A' → (∀ f ∈ A', i + 1 ≤ f.2) → A'.length ≤ 2 →
      ¬ A'.length + 1 ≤ 2 → ike 0 D ≤ i → i + 1 ≤ p → Brings I lam m i j X1 (some κ) (fun Y => plug A1' (pt S j Y)) →
      (∀ Y T2 X2, Ext T T2 → E I lam (some κ) (plug A1' (pt S j Y)) X2 →
        E I lam (some (ike (i + 1) A2)) (plug A1 (pt S j Y)) (pt (pt T2 p X2) p X2)) →
      ∃ V', (plug (A' ++ D) (pt (pt T p X1) p V) ⟶* plug D (pt V' 0 nil)) ∧
        E I lam (some (i + 1)) (plug (A1 ++ A2) (it S j (A1 ++ A2) k)) V' := by
    intro A1 S A2 A' D T p V X1 κ A1' k hc hA' l1 l2 hD hp hb hG
    obtain ⟨P, a, R, b, rfl⟩ := two p l1 l2
    obtain ⟨V', r, e⟩ := long hil hj (Q := plug A1 S) (H := fun Y => plug A1 (pt S j Y)) hc (hA' (P, a) (by simp)) (hA' (R, b) (by simp)) hp hb
      (fun Y T2 X2 x e q hq => (hG Y T2 X2 x e).down rfl (ikeq hq))
      (fun o V e => by rw [← plug_app] at e ⊢; exact e.low rfl) k D (i + 1) le_rfl
    refine ⟨V', ?_, by rw [it_rec]; exact e⟩
    refine (erase' (ex_bd m) _ _ _ _).trans ((lower (ex_bd m) _ _ hp).trans (ReflTransGen.trans ?_ r))
    exact .single (.go _ _ _ i (k + 2) (bd hA' l1 hD))
  induction h with
  | bot X =>
    intro A S h
    have := congrArg dl h; rw [dl_plug] at this; simp [dl] at this
  | ins k V _ ih =>
    intro A1 S h hA A2 A' D k hc o h2 h3 l hD
    obtain ⟨V, r, e⟩ := ih h hA A2 A' D k hc o h2 h3 l hD
    exact ⟨V, (cut _ _ _ _).trans r, e⟩
  | @pt S0 S0' l0 l1 Z Z' V hk h1 hZ ih1 ih =>
    clear ih1
    intro A1 S h hA A2 A' D k hc _ h2 h3 l hD
    rcases List.eq_nil_or_concat A1 with rfl | ⟨A1, ⟨P0, l'⟩, rfl⟩
    · cases h
      obtain ⟨V', r, e⟩ := short (m := m) h1 hj (hc.rebase (hj.1.trans hil.le) fun f hf => (hj.1.trans (Nat.le_succ i)).trans (h3 f hf)) k D (i + 1) hc
      refine ⟨V', ?_, e⟩
      refine (((cut _ _ _ _).trans (erase' (ex_bd m) _ _ _ _)).trans (lower (ex_bd m) _ _ hk.1)).trans (ReflTransGen.trans ?_ r)
      exact .single (.go _ _ _ i (k + 2) (bd h3 l hD))
    · rw [List.concat_eq_append] at hA h ⊢
      rw [plug_app] at h
      cases h
      have hl : i + 1 ≤ l0 := hA (S0, l0) (by simp)
      have hA0 : ∀ f ∈ A1, i + 1 ≤ f.2 := fun f hf => hA f (by simp [hf])
      by_cases q : A'.length + 1 ≤ 2
      · obtain ⟨V', r, e⟩ := ih rfl hA0 ((S0, l0) :: A2) ((S0', l1) :: A') D k (.same hk hc h1) (.inr rfl)
          (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hl, h2 f hf])
          (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hl.trans hk.1, h3 f hf]) (by simpa using q) hD
        refine ⟨V', (cut _ _ _ _).trans r, ?_⟩
        rw [List.append_assoc]; exact e
      · refine far k hc h3 l q hD (hl.trans hk.1) (claim hil hm hj hZ rfl hA0 fun κ hκ => by cases hκ; exact hl) ?_
        intro Y T2 X2 x e
        rw [plug_app]; exact .of _ (.pt X2 hk (x.e h1) e)
  | of q _ ih =>
    intro A1 S h hA A2 A' D k hc _ h2 h3 l hD
    exact ih h hA A2 A' D k hc (.inl rfl) h2 h3 l hD
  | @wrap q p X X' T V hp hX ih =>
    intro A1 S h hA A2 A' D k hc o h2 h3 l hD
    obtain rfl : q = ike (i + 1) A2 := by rcases o with o | o <;> cases o; rfl
    have hp' : i + 1 ≤ p := (ike1 h2).trans hp.1
    by_cases q : A'.length + 1 ≤ 2
    · obtain ⟨V', r, e⟩ := ih h hA A2 ((T, p) :: A') D k (.wrap T hc hp) (.inr rfl) h2
        (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hp', h3 f hf]) (by simpa using q) hD
      exact ⟨V', (cut _ _ _ _).trans r, e⟩
    · refine far k hc h3 l q hD hp' (claim hil hm hj hX h hA fun κ hκ => by cases hκ; exact ike1 h2) ?_
      intro Y T2 X2 _ e
      exact .wrap T2 X2 hp e

/-! ## The simulation -/
theorem rep_e {P P' j j' S X'} (hj : Rz I j j') (hP : E I lam none P P') (hS : E I lam (some j) S X') (k) : E I lam none (rep P j S k) (rep P' j' X' (2 * k + 1)) := by
  induction k with
  | zero => exact .pt X' hj hP hS
  | succ k ih => exact .pt X' hj ih hS
theorem zero_out {q C C'} (h : CE I lam q C C') : ∀ {P j B S X'} (k D), C = (P, j) :: B → E I lam (some j) S X' →
    ∃ V, (plug (C' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E I lam (some q) (plug B (rep P j S k)) V := by
  induction h with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | @same C C' P0 P' j0 j1 hk c hP ih =>
    intro P j B S X' k D h e
    cases h
    obtain ⟨V, r, e'⟩ := out (m := m) c D (.of _ (rep_e hk hP e k))
    refine ⟨V, ReflTransGen.trans ?_ r, e'⟩
    exact ((ReflTransGen.single (.zero P' _ (C' ++ D) X' (2 * k + 2))).trans (erase' (ex_bd m) _ _ _ _)).trans
      (lower (ex_bd m) _ _ (Nat.zero_le _))
  | @wrap C C' p T c hp ih =>
    intro P j B S X' k D h e
    subst h
    obtain ⟨V, r, e'⟩ := ih k D rfl (.wrap T X' hp e)
    exact ⟨V, (dup _ _ _ _).trans r, e'⟩
/-- The smaller leaf stops at the parent, the greater one passes the points `A`: this lifts the contents. -/
theorem lifted {S S' i j} {A : Ctx} (hj : Rz I j i) (hS : E I lam none S S') (hA : CE I lam j [] A) : ∀ k D,
    ∃ X, (plug D (it S' i A (k + 2)) ⟶* plug D (pt X 0 nil)) ∧ E I lam none (it S j [] k) X := by
  intro k
  induction k with
  | zero =>
    intro D
    refine ⟨pt S' i nil, ?_, .ins _ _ hS⟩
    obtain ⟨N1, l1, N2, hN⟩ := plug_pt A S' i (plug A S')
    change plug D (pt S' i (plug A (pt S' i (plug A S')))) ⟶* _
    rw [hN]; exact spare _ _ _ _ _ _
  | succ k ih =>
    intro D
    obtain ⟨X, r, e⟩ := ih (A ++ ((S', i) :: D))
    obtain ⟨V, r', e'⟩ := out (m := m) hA ((S', i) :: D) (.of j e)
    refine ⟨pt (pt S' i V) i V, ?_, .pt V hj hS e'⟩
    rw [plug_app] at r
    exact (r.trans r').trans (dup _ _ _ _)

end way

/-! ## The answers to the four kinds of leaves -/
section leaves
variable {m : ℕ → ℕ∞} {I : Set ℕ} {lam : ℕ}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
/-- The last leaf is found again, with its own kind. -/
theorem leaf {C S k w'} (e : E I lam (some 0) (plug C (pt S k nil)) w') :
    ∃ C' S', (w' ⟶* plug C' (pt S' k nil)) ∧ CE I lam 0 C C' ∧ E I lam none S S' := by
  obtain ⟨C', Y', r, c, eY, _⟩ := dec (m := m) _ e
  obtain ⟨C'', S', k', Z', r1, hk, c', eS, _⟩ := pl (m := m) eY rfl c (.inr rfl)
  exact ⟨C'', S', ((r.trans r1).trans (erase' (ex_bd m) _ _ _ _)).trans (lower (ex_bd m) _ _ hk.1), c', eS⟩
theorem ans_top {S w'} (e : E I lam (some 0) (pt S 0 nil) w') : ∃ V, (w' ⟶* pt V 0 nil) ∧ E I lam (some 0) S V := by
  obtain ⟨C', S', r, c, eS⟩ := leaf (m := m) (C := []) e
  obtain ⟨V, r', e'⟩ := out (m := m) c [] (.of _ eS)
  rw [List.append_nil] at r'
  exact ⟨V, r.trans r', e'⟩
theorem ans_zero {P j B S w'} (k) (e : E I lam (some 0) (plug ((P, j) :: B) (pt S 0 nil)) w') : ∃ V, (w' ⟶* pt V 0 nil) ∧ E I lam (some 0) (plug B (rep P j S k)) V := by
  obtain ⟨C', S', r, c, eS⟩ := leaf (m := m) e
  obtain ⟨V, r', e'⟩ := zero_out (m := m) c k [] rfl (.of _ eS)
  rw [List.append_nil] at r'
  exact ⟨V, r.trans r', e'⟩
/-- A leaf that stops at its own point; in the greater word it may pass points that lie between. -/
theorem ans_stay {B S i j w'} (k) (hj : Rz I j i) (hw : j ≤ lam ∨ m (i + 1) = 0) (e : E I lam (some 0) (plug B (pt S (i + 1) nil)) w') :
    ∃ V, (w' ⟶* pt V 0 nil) ∧ E I lam (some 0) (plug B (it S j [] k)) V := by
  obtain ⟨C', S', r, c, eS⟩ := leaf (m := m) e
  obtain ⟨A', B', rfl, hb⟩ := ex_bd m (i + 1) C'
  have hw : CE I lam j [] A' := by
    rcases hw with h | h
    · exact CE.wraps h fun f hf => (hj.1.trans (Nat.le_succ i)).trans (hb.1 f hf)
    · have := hb.2.1; rw [h] at this
      rw [List.length_eq_zero_iff.1 (by exact_mod_cast nonpos_iff_eq_zero.1 this : A'.length = 0)]; exact .nil
  obtain ⟨X, r2, e2⟩ := lifted (m := m) hj eS hw k (A' ++ B')
  obtain ⟨V, r3, e3⟩ := out (m := m) c [] (.of _ e2)
  rw [List.append_nil] at r3
  exact ⟨V, ((r.tail (.go A' B' S' i (k + 2) hb)).trans r2).trans r3, e3⟩
/-- A leaf with the bound 1 that passes a point of kind > lam: nothing stands between. -/
theorem ans_one {P a B S i w'} (k) (ha : lam < a) (hi : i + 1 ≤ a) (h1 : m (i + 1) = 1) (e : E I lam (some 0) (plug ((P, a) :: B) (pt S (i + 1) nil)) w') :
    ∃ V, (w' ⟶* pt V 0 nil) ∧ E I lam (some 0) (plug ((P, a) :: B) (it S i [(P, a)] k)) V := by
  obtain ⟨C', S', r, c, eS⟩ := leaf (m := m) e
  cases c with
  | wrap T c hp => have : a ≤ lam := hp.2; omega
  | @same _ C3 _ P' _ a' hk c hP =>
    have hc : ∀ q, CE I lam q [(P, a)] [(P', a')] := fun q => .same hk .nil hP
    obtain ⟨V, r2, e2⟩ := short (m := m) eS (Rz.refl i) (hc i) k C3 (ike 0 B) (hc _)
    obtain ⟨V3, r3, e3⟩ := out (m := m) c [] e2
    rw [List.append_nil] at r3
    have call : Step (Bd m) (plug ((P', a') :: C3) (pt S' (i + 1) nil)) (plug ((P', a') :: C3) (it S' i [(P', a')] (k + 2))) :=
      .go [(P', a')] _ _ i (k + 2) ⟨by simpa using hi.trans hk.1, by rw [h1]; simp, fun _ _ _ _ => by rw [h1]; simp⟩
    exact ⟨V3, ((r.tail call).trans r2).trans r3, e3⟩
/-- A leaf of a kind in I that passes all points A. -/
theorem ans_big {A B S i j w'} (k) (hil : i < lam) (q : i + 1 ∈ I) (hm : 2 ≤ m (i + 1)) (hj : Rz I j i) (hA : ∀ f ∈ A, i + 1 ≤ f.2) (hB : ike 0 B ≤ i)
    (e : E I lam (some 0) (plug (A ++ B) (pt S (i + 1) nil)) w') : ∃ V, (w' ⟶* pt V 0 nil) ∧ E I lam (some 0) (plug (A ++ B) (it S j A k)) V := by
  rw [plug_app] at e ⊢
  obtain ⟨C', Y', r, c, eY, hk⟩ := dec (m := m) _ e
  have hC : ike 0 C' ≤ i := by
    by_contra x
    have := hk.2 _ q (by omega); omega
  obtain ⟨W, X2, r1, c1, hW, e2⟩ : ∃ W X2, (∀ D, plug D Y' ⟶* plug (W ++ D) X2) ∧ CE I lam (ike 0 B) [] W ∧ ike 0 (W ++ C') ≤ i ∧
      E I lam (some (i + 1)) (plug A (pt S (i + 1) nil)) X2 := by
    rcases settle (m := m) (i := i) hil eY rfl with h1 | ⟨W, X2, r, c, l, e⟩
    · exact ⟨[], Y', fun D => .refl, .nil, hC, h1⟩
    · exact ⟨W, X2, r, c, l C', e⟩
  obtain ⟨V, r2, e3⟩ := run hil hm hj e2 rfl hA [] [] (W ++ C') k .nil (.inr rfl) (by simp) (by simp) (by simp) hW
  rw [List.append_nil] at e3
  obtain ⟨V2, r3, e4⟩ := out (m := m) c1 C' (e3.down rfl (hB.trans (Nat.le_succ i)))
  obtain ⟨V3, r4, e5⟩ := out (m := m) c [] e4
  rw [List.append_nil] at r4
  exact ⟨V3, (((r.trans (r1 C')).trans r2).trans r3).trans r4, e5⟩
end leaves

/-! ## The order without the further points, in front of the order -/
section small
variable {I : Set ℕ} {lam : ℕ}
inductive G (I : Set ℕ) (lam : ℕ) : Option ℕ → F → F → Prop
  | bot (X) : G I lam none nil X
  | pt {S S' k k' Z Z'} : Rz I k k' → G I lam none S S' → G I lam (some k) Z Z' → G I lam none (pt S k Z) (pt S' k' Z')
  | of {X X'} (q) : G I lam none X X' → G I lam (some q) X X'
  | wrap {q p X X'} (T) : q ≤ p ∧ q ≤ lam → G I lam (some q) X X' → G I lam (some q) X (pt T p X')
theorem G.refl : ∀ X, G I lam none X X
  | nil => .bot _
  | .pt S k X => .pt (.refl k) (G.refl S) (.of k (G.refl X))
theorem plug_g : ∀ C {Y Y'}, G I lam none Y Y' → G I lam none (plug C Y) (plug C Y')
  | [], _, _, h => h
  | (_, k) :: C, _, _, h => plug_g C (.pt (.refl k) (.refl _) (.of k h))
theorem it_g {s k k' A} (hk : Rz I k k') : ∀ n, G I lam none (it s k A n) (it s k' A n)
  | 0 => .refl _
  | n + 1 => .pt hk (.refl _) (.of _ (plug_g A (it_g hk n)))
theorem comp_pt {S S' k k' Z Z'} (hk : Rz I k k') (h1 : ∀ W, E I lam none S' W → E I lam none S W) (h2 : ∀ W, E I lam (some k) Z' W → E I lam (some k) Z W) {o Y W}
    (e : E I lam o Y W) : Y = pt S' k' Z' → o = none → E I lam none (pt S k Z) W := by
  induction e with
  | bot => intro h; cases h
  | ins k V _ ih => exact fun h o => .ins k V (ih h o)
  | pt V hk' e1 e2 => intro h _; cases h; exact .pt V ⟨hk.1.trans hk'.1, fun i hi l => hk.2 i hi (hk'.2 i hi l)⟩ (h1 _ e1) (h2 _ (e2.down rfl hk.1))
  | of => intro _ o; cases o
  | wrap => intro _ o; cases o
theorem comp_of {X X'} (h : ∀ W, E I lam none X' W → E I lam none X W) {o Y W} (e : E I lam o Y W) : ∀ {q}, Y = X' → o = some q → E I lam (some q) X W := by
  induction e with
  | bot => intro _ _ o; cases o
  | ins k V _ ih => exact fun h o => .ins k V (ih h o)
  | pt => intro _ _ o; cases o
  | of q e => intro _ h' o; cases o; subst h'; exact .of _ (h _ e)
  | wrap T V hp _ ih => intro _ h' o; cases o; exact .wrap T V hp (ih h' rfl)
theorem comp_wrap {q p T X X'} (hp : q ≤ p ∧ q ≤ lam) (h : ∀ W, E I lam (some q) X' W → E I lam (some q) X W) {o Y W} (e : E I lam o Y W) :
    Y = pt T p X' → (o = none ∨ o = some q) → E I lam (some q) X W := by
  induction e with
  | bot => intro h; cases h
  | ins k V _ ih => exact fun h o => .ins k V (ih h o)
  | pt V hk e1 e2 => intro h' _; cases h'; exact .wrap _ V ⟨hp.1.trans hk.1, hp.2⟩ (h _ (e2.down rfl hp.1))
  | of _ _ ih => exact fun h _ => ih h (.inl rfl)
  | wrap T V hp' _ ih =>
    intro h' o
    rcases o with o | o
    · cases o
    · cases o; exact .wrap T V hp' (ih h' (.inr rfl))
theorem comp {o X Y} (h : G I lam o X Y) : ∀ W, E I lam o Y W → E I lam o X W := by
  induction h with
  | bot => exact fun W _ => .bot W
  | pt hk _ _ h1 h2 => exact fun W e => comp_pt hk h1 h2 e rfl rfl
  | of q _ ih => exact fun W e => comp_of ih e rfl rfl
  | wrap T hp _ ih => exact fun W e => comp_wrap hp ih e rfl (.inr rfl)
end small

/-! ## The calls without bounds -/
section calls
open RoadFootOnesLow (Mo bs tw ew Im ImC Lf plug_im inv it_im rep_im head_r split u_go U)
/-- The kinds of the picture: κ 1, …, κ K with bounds from 2 on, then c kinds with the bound 1, then e kinds with the bound 0. -/
structure Kq (K c e : ℕ) (κ : ℕ → ℕ) (m : ℕ → ℕ∞) : Prop where
  mono : StrictMono κ
  z : κ 0 = 0
  hi : ∀ j, 1 ≤ j → j ≤ K → 2 ≤ m (κ j)
  one : ∀ j, K < j → j ≤ K + c → m (κ j) = 1
  lo : ∀ j, K + c < j → j ≤ K + c + e → m (κ j) = 0
def Ks (K : ℕ) (κ : ℕ → ℕ) : Set ℕ := {x | ∃ j, 1 ≤ j ∧ j ≤ K ∧ x = κ j}
variable {K c e : ℕ} {κ : ℕ → ℕ} {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
/-- **Each call without bounds has an answer in every word above the picture.** -/
theorem step (h : Kq K c e κ m) (c1 : 1 ≤ c) {u v w' u'} (hv : Im K c e κ .r u v) (ev : E (Ks K κ) (κ K) (some 0) v w') (s : U u u') :
    ∃ v' V, (w' ⟶* pt V 0 nil) ∧ Im K c e κ .r u' v' ∧ E (Ks K κ) (κ K) (some 0) v' V := by
  have pre : ∀ j, ∃ r, κ (j + 1) = r + 1 ∧ κ j ≤ r := fun j => by
    have : κ j < κ (j + 1) := h.mono (Nat.lt_succ_self j)
    exact ⟨κ (j + 1) - 1, by omega, by omega⟩
  have rz : ∀ {k k'}, κ K ≤ k → k ≤ k' → Rz (Ks K κ) k k' := fun a b => ⟨b, fun x ⟨j, _, j2, hx⟩ _ => by
    have := h.mono.monotone j2; omega⟩
  rcases inv hv .nil with ⟨rfl, rfl⟩ | ⟨M, D, D', Z, z, hD, hz, eu, ew'⟩
  · exfalso
    generalize e' : bs K c .r = Y at s
    change F.nil = Y at e'
    cases s with
    | top => cases e'
    | zero P j B S k => exact nil_ne e'
    | go A B S i k h => exact nil_ne e'
  change u = _ at eu; change v = _ at ew'
  subst eu ew'
  cases hz with
  | @low _ S s' k hS hk =>
    cases k with
    | zero =>
      rw [h.z] at ev
      generalize e' : plug D (pt S 0 nil) = Y at s
      cases s with
      | top S' =>
        obtain ⟨rfl, rfl, _⟩ := RoadFootRankLow.uniq (D' := []) e'
        cases hD
        obtain ⟨V, r, eV⟩ := ans_top (m := m) ev
        exact ⟨_, V, r, hS, eV⟩
      | zero P j B S' n =>
        obtain ⟨rfl, rfl, _⟩ := RoadFootRankLow.uniq e'
        obtain ⟨p, j', B', rfl, hn⟩ := rep_im hD hS
        obtain ⟨V, r, eV⟩ := ans_zero (m := m) n ev
        exact ⟨_, V, r, hn n, eV⟩
      | go A B S' i n _ => have := (RoadFootRankLow.uniq e').2.2; omega
    | succ i =>
      obtain ⟨A, B, rfl, hA, hB⟩ := RoadFootZerosGame.ex_stop i D
      obtain ⟨n, rfl⟩ := u_go s rfl hA hB
      obtain ⟨A', B', rfl, h1, h2, h3⟩ := split h.mono hD fun f B' e => (hB f B' e).trans (by omega)
      obtain ⟨r, hr, hr'⟩ := pre i
      have hm := h.hi (i + 1) (by omega) hk
      have hl := h.mono.monotone hk
      have h3 := h3 (i + 1) hk hA
      have hq : κ (i + 1) ∈ Ks K κ := ⟨i + 1, by omega, hk, rfl⟩
      rw [hr] at hm hl h3 hq ev
      have hj : Rz (Ks K κ) (κ i) r := ⟨hr', fun x ⟨j, _, _, hx⟩ l => by
        subst hx
        refine h.mono.monotone (Nat.le_of_lt_succ (h.mono.lt_iff_lt.1 ?_)); rw [Nat.succ_eq_add_one, hr]; omega⟩
      have hB' : ike 0 B' ≤ r := by
        rcases head_r h1 with ⟨_, e2⟩ | ⟨P, k, C1, p, C', e1, e2, _⟩
        · rw [e2]; exact Nat.zero_le _
        · rw [e2]; exact (h.mono.monotone (hB _ _ e1)).trans hr'
      obtain ⟨V, r, eV⟩ := ans_big (m := m) n (by omega) hq hm hj h3 hB' ev
      exact ⟨_, V, r, plug_im hD (it_im h2 hS (by omega) n), eV⟩
  | @one S s' i hS hi =>
    have hB : ∀ f B', D = f :: B' → f.2 ≤ K := fun f B' e => by
      rcases head_r hD with ⟨e2, _⟩ | ⟨P, k, C1, p, C', e1, e2, hk⟩
      · rw [e2] at e; cases e
      · rw [e1] at e; cases e; exact hk
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ := u_go (A := []) (B := D) s rfl (by simp) hB
      obtain ⟨r, hr, hr'⟩ := pre (K + c - 1)
      rw [show K + c - 1 + 1 = K + c by omega] at hr
      rw [Nat.add_zero, hr] at ev
      obtain ⟨V, r, eV⟩ := ans_stay (m := m) n (rz le_rfl ((h.mono.monotone (by omega : K ≤ K + c - 1)).trans hr')) (.inl le_rfl) ev
      exact ⟨_, V, r, plug_im hD (it_im (A := []) (A' := []) (fun h => h) hS le_rfl n), eV⟩
    | succ i =>
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have s2 : U (plug ((ew K (c + 1) i, K + 1) :: (S, K + 1) :: D) (pt (tw K c) (K + 1) nil)) u' := s
      obtain ⟨n, rfl⟩ := u_go (A := [(ew K (c + 1) i, K + 1), (S, K + 1)]) (B := D) s2 rfl (by simp) hB
      obtain ⟨r, hr, hr'⟩ := pre (K + (c + 1) + i)
      have key : ∀ n, ∃ x, Im K (c + 1) e κ (.s (c + 1)) (it (tw K c) K [(ew K (c + 1) i, K + 1), (S, K + 1)] n) x ∧
          G (Ks K κ) (κ K) none (pt s' (κ (K + (c + 1) + i)) (pt nil (κ (K + (c + 1))) x)) (it s' r [] (3 * n + 2)) := fun n => by
        have q1 : Rz (Ks K κ) (κ (K + (c + 1) + i)) r := rz (h.mono.monotone (by omega)) hr'
        have q2 : Rz (Ks K κ) (κ (K + (c + 1))) r := rz (h.mono.monotone (by omega)) ((h.mono.monotone (by omega)).trans hr')
        have q3 : Rz (Ks K κ) (κ K) r := rz le_rfl ((h.mono.monotone (by omega)).trans hr')
        induction n with
        | zero => exact ⟨nil, .base (.s (c + 1)), .pt q1 (.refl _) (.of _ (.pt q2 (.bot _) (.of _ (.bot _))))⟩
        | succ n ih =>
          obtain ⟨x, h1, h2⟩ := ih
          refine ⟨_, .low le_rfl (.base (.s (c + 1))) (.one (by omega) hS (.two (by omega) le_rfl (.base (.o i)) h1)), ?_⟩
          rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by ring]
          exact .pt q1 (.refl _) (.of _ (.pt q2 (.bot _) (.of _ (.pt q3 (.bot _) (.of _ h2)))))
      obtain ⟨x, h1, h2⟩ := key n
      have hm := h.lo (K + (c + 1) + (i + 1)) (by omega) (by omega)
      rw [← Nat.add_assoc, hr] at ev hm
      obtain ⟨V, r, eV⟩ := ans_stay (m := m) (3 * n + 2) (Rz.refl r) (.inr hm) ev
      exact ⟨_, V, r, plug_im hD (.one (by omega) hS (.two (by omega) le_rfl (.base (.o i)) h1)), comp (.of _ (plug_g _ h2)) _ eV⟩
  | @two i S s' a hS a1 a2 =>
    cases hD with
    | @one D D' P p _ hD hi hP =>
      have hB : ∀ f B', D = f :: B' → f.2 ≤ K := fun f B' e => by
        rcases head_r hD with ⟨e2, _⟩ | ⟨P, k, C1, p, C', e1, e2, hk⟩
        · rw [e2] at e; cases e
        · rw [e1] at e; cases e; exact hk
      have hq : κ (K + a) ≤ κ (K + c + i) := h.mono.monotone (by omega)
      have hl : κ K < κ (K + c + i) := h.mono (by omega)
      have hm := h.one (K + a) (by omega) (by omega)
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨r, hr, hr'⟩ := pre (K + a)
      rw [← Nat.add_assoc, hr] at ev hq hm
      cases a with
      | zero =>
        obtain ⟨n, rfl⟩ := u_go (A := [(P, K + 1)]) (B := D) s rfl (by simp) hB
        obtain ⟨V, r, eV⟩ := ans_one (m := m) n hl hq hm ev
        exact ⟨_, V, r, plug_im (.one hD hi hP) (it_im (A := [(P, K + 1)]) (A' := [(p, κ (K + c + i))]) (fun h => .one hi hP h) hS le_rfl n),
          comp (.of _ (plug_g _ (it_g (rz le_rfl hr') n))) _ eV⟩
      | succ a =>
        have s2 : U (plug ((S, K + 1) :: (P, K + 1) :: D) (pt (tw K a) (K + 1) nil)) u' := s
        obtain ⟨n, rfl⟩ := u_go (A := [(S, K + 1), (P, K + 1)]) (B := D) s2 rfl (by simp) hB
        have q1 : Rz (Ks K κ) (κ (K + (a + 1))) r := rz (h.mono.monotone (by omega)) hr'
        have key : ∀ n, ∃ x, Im K c e κ (.s (a + 1)) (it (tw K a) K [(S, K + 1), (P, K + 1)] n) x ∧
            G (Ks K κ) (κ K) none (pt s' (κ (K + (a + 1))) x) (it s' r [(p, κ (K + c + i))] (2 * n + 1)) := fun n => by
          induction n with
          | zero => exact ⟨nil, .base (.s (a + 1)), .pt q1 (.refl _) (.of _ (.bot _))⟩
          | succ n ih =>
            obtain ⟨x, h1, h2⟩ := ih
            refine ⟨_, .low le_rfl (.base (.s (a + 1))) (.one hi hP (.two (by omega) (by omega) hS h1)), ?_⟩
            rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
            refine .pt q1 (.refl _) (.of _ (.pt (rz le_rfl hl.le) (.bot _) (.wrap _ ⟨(h.mono.monotone (by omega)).trans q1.1, le_rfl⟩ (.of _ ?_))))
            exact .pt (.refl _) (.refl _) (.of _ h2)
        obtain ⟨x, h1, h2⟩ := key n
        obtain ⟨V, r, eV⟩ := ans_one (m := m) (2 * n + 1) hl hq hm ev
        exact ⟨_, V, r, plug_im (.one hD hi hP) (.two (by omega) (by omega) hS h1), comp (.of _ (plug_g _ h2)) _ eV⟩

theorem rank_le (h : Kq K c e κ m) (c1 : 1 ≤ c) {u} (a : Acc (Dn (RoadFootReachMono.Max Set.univ)) u) :
    ∀ {v w'}, Im K c e κ .r u v → E (Ks K κ) (κ K) (some 0) v w' → ∀ b : Acc (Dn (Bd m)) w', a.rank ≤ b.rank := by
  induction a with
  | intro u a ih =>
    intro v w' hv ev b
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨u', s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨v', V, r, i, e'⟩ := step h c1 hv ev s
    obtain ⟨b', l⟩ := rank_trans b (TransGen.tail' r (.top V))
    exact (ih u' s i e' b').trans_lt l

/-- **From below**, for the bounds `m`, those from 2 on finite or not. -/
theorem start_ge (h : Kq K c e κ m) (c1 : 1 ≤ c) {t} (ht : κ (K + c + e) ≤ t) :
    (ends (pt nil 0 (pt nil (K + 1) (ew K c (e + 1))))).rank ≤ (ends_bd m (RoadFootTwoAll.start t)).rank := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨u, s⟩ => Order.succ_le_of_lt ?_
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have s2 : U (plug ((ew K (c + 1) e, K + 1) :: (nil, K + 1) :: [(nil, 0)]) (pt (tw K c) (K + 1) nil)) u := s
  obtain ⟨n, rfl⟩ := u_go (A := [(ew K (c + 1) e, K + 1), (nil, K + 1)]) (B := [(nil, 0)]) s2 rfl (by simp) fun f B' e => by cases e; exact Nat.zero_le _
  have rz : ∀ {k}, K ≤ k → k ≤ K + (c + 1) + e → Rz (Ks K κ) (κ k) t := fun a b => ⟨(h.mono.monotone b).trans ht, fun x ⟨j, _, j2, hx⟩ _ => by
    have := h.mono.monotone (j2.trans a); omega⟩
  have key : ∀ n, ∃ x, Im K (c + 1) e κ (.s (c + 1)) (it (tw K c) K [(ew K (c + 1) e, K + 1), (nil, K + 1)] n) x ∧
      G (Ks K κ) (κ K) none (pt nil (κ (K + (c + 1) + e)) (pt nil (κ (K + (c + 1))) x)) (it nil t [] (3 * n + 2)) := fun n => by
    induction n with
    | zero => exact ⟨nil, .base (.s (c + 1)), .pt (rz (by omega) le_rfl) (.bot _) (.of _ (.pt (rz (by omega) (by omega)) (.bot _) (.of _ (.bot _))))⟩
    | succ n ih =>
      obtain ⟨x, h1, h2⟩ := ih
      refine ⟨_, .low le_rfl (.base (.s (c + 1))) (.one le_rfl (.base .r) (.two (by omega) le_rfl (.base (.o e)) h1)), ?_⟩
      rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by ring]
      exact .pt (rz (by omega) le_rfl) (.bot _) (.of _ (.pt (rz (by omega) (by omega)) (.bot _) (.of _ (.pt (rz le_rfl (by omega)) (.bot _) (.of _ h2)))))
  obtain ⟨x, h1, h2⟩ := key n
  have i1 := Im.low (K := K) (c := c + 1) (e := e) (κ := κ) (Nat.zero_le K) (.base .r) (.one le_rfl (.base .r) (.two (by omega) le_rfl (.base (.o e)) h1))
  rw [h.z] at i1
  obtain ⟨V, r, eV⟩ := short (m := m) (I := Ks K κ) (lam := κ K) (S := nil) (S' := nil) (i := t) (.bot _) (Rz.refl t) .nil (3 * n + 2) [(nil, 0)] 0 .nil
  have b0 : Bd m (t + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have g : TransGen (Step (Bd m)) (RoadFootTwoAll.start t) (pt (pt nil 0 V) 0 V) :=
    TransGen.trans_left (.single (.go [] [(nil, 0)] nil t (3 * n + 2 + 2) b0)) (r.trans ((dup nil 0 [] V).tail (.top _)))
  obtain ⟨b, l⟩ := rank_trans (ends_bd m _) g
  exact (rank_le h c1 (ends _) i1 (.of _ (.pt V (.refl 0) (.bot nil) (comp (.of _ h2) _ eV))) b).trans_lt l
end calls

/-! ## The table -/
section table
open RoadFootReachCount RoadFootOnesSize RoadFootTermRank RoadFootBoundTable
open RoadFootRule (big)
open RoadFootTwoAll (start)
variable {m : ℕ → ℕ∞} {lam p e : ℕ}
/-- From below, for all bounds; the last bound 1 at p + 1 > `lam`, then e bounds 0. (If a bound from 2 on stands between, this is only not the best value.) -/
theorem lower_one (hp : lam ≤ p) (hp1 : m (p + 1) = 1) (h : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends (word (term (lv (big m) lam) (nu lam m (p + 1)) e))).rank ≤ (ends_bd m (start (p + 1 + e))).rank := by
  classical
  let m2 : ℕ → ℕ∞ := fun i => if i ≤ lam then ⊤ else m i
  have a2 : ∀ {i}, lam < i → m2 i = m i := fun h => if_neg (by omega)
  rw [word_term, ← nu_congr (m := m2) (m' := m) (p + 1) fun i h h' => a2 h]
  obtain ⟨κ1, k1, k2, k3, k4⟩ := RoadFootAllSize.ex_enum (big m) lam
  have q1 : m2 (p + 1) = 1 := by rw [a2 (by omega)]; exact hp1
  obtain ⟨κ2, j1, j2⟩ := ex_kp (m := m2) (e := e) hp (fun i _ h' => if_pos h') q1 fun i h' h'' => by rw [a2 (by omega)]; exact h i h' h''
  set c := nu lam m2 (p + 1)
  set l := lv (big m) lam
  have c1 : 1 ≤ c := by rw [show c = _ from nu_one hp q1]; omega
  have k5 : ∀ j, l < j → (if j ≤ l then κ1 j else κ2 (lam + (j - l))) = κ2 (lam + (j - l)) := fun j h => if_neg (by omega)
  have k6 : ∀ j, l < j → m (κ2 (lam + (j - l))) = m2 (κ2 (lam + (j - l))) := fun j h => (a2 (by have := j1.mono.le_apply (x := lam + (j - l)); omega)).symm
  refine start_ge (κ := fun j => if j ≤ l then κ1 j else κ2 (lam + (j - l))) ⟨RoadFootAllSize.glue k1 j1.mono k4, by simpa using k2, fun j x y => ?_, fun j x y => ?_, fun j x y => ?_⟩ c1 ?_
  · simp only [y, if_true]; exact k3 j x y
  · simp only [k5 j x, k6 j x]; exact j1.one _ (by omega) (by omega)
  · simp only [k5 j (by omega), k6 j (by omega)]; exact j1.lo _ (by omega) (by omega)
  · simp only [k5 (l + c + e) (by omega)]
    rw [show lam + (l + c + e - l) = lam + c + e by omega]; exact j2
/-- **The table, for every list of bounds**: the size of 0 (t + 2) is the value read off from left to right. -/
theorem table_all (m : ℕ → ℕ∞) (t) : (ends_bd m (start t)).rank = (ends (val (st m t))).rank := by
  obtain ⟨lam, h1, h2, h3, h4, h5⟩ := st_spec m t
  by_cases hc : (st m t).2.1 ≤ 1
  · exact table m t (.inr hc)
  refine le_antisymm (table_le m t) ?_
  rcases hs : st m t with ⟨K, c, e⟩
  rw [hs] at h3 h5 hc
  simp only at h3 h5 hc
  subst h3
  rcases h5 with ⟨rfl, _, _⟩ | ⟨p, u1, u2, u3, u4, u5⟩
  · omega
  · subst u2
    have := lower_one u1 u3 u5
    rw [← u4] at this
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    exact this
/-- The table for plain words: a limit `m j` for each jump j from 2 on, a number or none; start 0 (t + 2). -/
theorem table_words_all (m : ℕ → Option ℕ) (t) :
    (RoadFootWords.ends m (N := t + 2) (by omega)).rank = (ends (val (st (RoadFootWords.bound m) t))).rank := by
  rw [RoadFootWords.rank_start m t]; exact table_all _ t
/-- The first list that was open: bounds (2, 1, 1), start 0 5; the size is that of the bounds (none, 1, 1), D_0 (Ω^(Ω²)), Ω = D_2 0. -/
theorem two_one_one : (ends_bd (fun i => if i = 1 then 2 else 1) (start 3)).rank = (ends (word (term 1 2 0))).rank := by
  rw [table_all]
  have : st (fun i => if i = 1 then 2 else 1) 3 = (1, 2, 0) := by simp [st]
  rw [this]; rfl
end table
end LogicUnity.CrossRepo.RoadFootTwoOnes
