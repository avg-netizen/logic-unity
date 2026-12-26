import LogicUnity.CrossRepo.RoadFootTwoAll
import LogicUnity.CrossRepo.RoadFootAllSize

/-!
# Finite bounds from 2 on, with one bound 1 behind them

`size_two`: any list with exactly one bound 1 behind the last bound from 2 on (finite or not) and otherwise bounds 0 there. The size is the one that the list has with "none" in place of
the finite bounds.

The way: `RoadFootTwoAll` once more, its order with one restriction. There contents may be lifted above new points, also between a point and what stands in it; a leaf with the bound 1 would
pass only the new point. Here (`E lam`) this is forbidden for the contents of points of kind > lam, lam + 1 the kind with the bound 1. Nothing in the old proof needs it there: new points are
put only above contents of the kinds that a leaf of kind ≤ lam + 1 leaves behind, and leaves of kind > lam + 1 pass nothing. So a leaf with the bound 1 finds just the point that it has to
pass (`sim`). With a second bound 1 behind the first this no longer works.
-/
namespace LogicUnity.CrossRepo.RoadFootTwoOne
open Relation RoadFootReachMono RoadFootReachMono.F
open RoadFootReachCount (ex_bd)
open RoadFootTwoEnough (some_leaf lk dl lk_plug dl_plug le_of_lt)
open RoadFootReachEnds

/-! ## The order -/
/-- `E lam none X X'`: `X'` comes from `X` by inserting points, and **behind each point of `X` there stands in `X'` one more point of the
same kind**, with any contents. `E lam (some q) X X'`, for contents of a point of kind `q`: moreover all of it may stand above new points
of kind at least `q`, also with one more point behind. -/
inductive E (lam : ℕ) : Option ℕ → F → F → Prop
  | bot (X) : E lam none nil X
  | ins {S S'} (k V) : E lam none S S' → E lam none S (pt S' k V)
  | pt {S S' k Z Z'} (V) : E lam none S S' → E lam (some k) Z Z' → E lam none (pt S k Z) (pt (pt S' k Z') k V)
  | of {X X'} (q) : E lam none X X' → E lam (some q) X X'
  | wrap {q p X X'} (T V) : q ≤ p ∧ q ≤ lam → E lam (some q) X X' → E lam (some q) X (pt (pt T p X') p V)
variable {lam : ℕ}
theorem E.down {o X X'} (h : E lam o X X') : ∀ {q q'}, o = some q → q' ≤ q → E lam (some q') X X' := by
  induction h with
  | bot X => intro _ _ h; cases h
  | ins => intro _ _ h; cases h
  | pt => intro _ _ h; cases h
  | of q h _ => intro _ q' _ _; exact .of q' h
  | wrap T V hp _ ih => intro _ _ h l; cases h; exact .wrap T V ⟨l.trans hp.1, l.trans hp.2⟩ (ih rfl l)
theorem E.low {o X X'} (h : E lam o X X') : ∀ {A S i Y}, X = plug A (F.pt S i Y) → E lam o (plug A S) X' := by
  induction h with
  | bot X =>
    intro A S i Y h
    have := congrArg dl h; rw [dl_plug] at this; simp [dl] at this
  | ins k V _ ih => intro _ _ _ _ h; exact .ins k V (ih h)
  | @pt S0 S0' k Z Z' V h1 h2 _ ih =>
    intro A S i Y h
    rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, l⟩, rfl⟩
    · cases h; exact .ins _ _ (.ins _ _ h1)
    · rw [List.concat_eq_append, plug_app] at h ⊢
      cases h; exact .pt V h1 (ih rfl)
  | of q _ ih => intro _ _ _ _ h; exact .of q (ih h)
  | wrap T V hp _ ih => intro _ _ _ _ h; exact .wrap T V hp (ih h)

def ike (q : ℕ) : Ctx → ℕ | [] => q | (_, k) :: _ => k
/-- Contexts side by side. -/
inductive CE (lam q : ℕ) : Ctx → Ctx → Prop
  | nil : CE lam q [] []
  | same {C C' P P' k} : CE lam q C C' → E lam none P P' → CE lam q ((P, k) :: C) ((P', k) :: C')
  | wrap {C C' p} (T) : CE lam q C C' → ike q C ≤ p ∧ ike q C ≤ lam → CE lam q C ((T, p) :: C')
theorem CE.wraps {q A} (hq : q ≤ lam) (h : ∀ f ∈ A, q ≤ f.2) : CE lam q [] A := by
  induction A with
  | nil => exact .nil
  | cons f A ih => exact .wrap f.1 (ih fun g hg => h g (by simp [hg])) ⟨h f (by simp), hq⟩
theorem CE.rebase {q q' A A'} (h : CE lam q A A') (hq : q' ≤ lam) (h' : ∀ f ∈ A', q' ≤ f.2) : CE lam q' A A' := by
  induction h with
  | nil => exact .nil
  | same _ hP ih => exact .same (ih fun g hg => h' g (by simp [hg])) hP
  | @wrap C C' p T _ hp ih =>
    refine .wrap T (ih fun g hg => h' g (by simp [hg])) ?_
    cases C with
    | nil => exact ⟨h' (T, p) (by simp), hq⟩
    | cons f C => exact hp
theorem CE.grow {q A P a A'} (h : CE lam q A ((P, a) :: A')) (k V) : CE lam q A ((pt P k V, a) :: A') := by
  cases h with
  | same c hP => exact .same c (.ins k V hP)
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
theorem out {q A A'} (h : CE lam q A A') : ∀ {X X'} (D), E lam (some (ike q A)) X X' →
    ∃ V, (plug (A' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E lam (some q) (plug A X) V := by
  induction h with
  | nil => exact fun {X X'} D h => ⟨X', .refl, h⟩
  | @same C C' P P' k _ hP ih =>
    intro X X' D h
    obtain ⟨V, r, e⟩ := ih D (X := pt P k X) (.of _ (.pt X' hP h))
    exact ⟨V, (dup P' k (C' ++ D) X').trans r, e⟩
  | @wrap C C' p T _ hp ih =>
    intro X X' D h
    obtain ⟨V, r, e⟩ := ih D (.wrap T X' hp h)
    exact ⟨V, (dup T p (C' ++ D) X').trans r, e⟩
theorem pl {o W X'} (h : E lam o W X') : ∀ {P k X q C C'}, W = pt P k X → CE lam q C C' → (o = none ∨ o = some (ike q C)) →
    ∃ C'' P' Z', (plug C' X' ⟶* plug C'' (pt P' k Z')) ∧ CE lam q C C'' ∧ E lam none P P' ∧ E lam (some k) X Z' := by
  induction h with
  | bot => intro _ _ _ _ _ _ h; cases h
  | ins k V _ ih =>
    intro _ _ _ _ _ C' h c _
    obtain ⟨C'', P', Z', r, rest⟩ := ih h c (.inl rfl)
    exact ⟨C'', P', Z', (cut _ _ _ _).trans r, rest⟩
  | pt V h1 h2 => intro _ _ _ _ _ C' h c _; cases h; exact ⟨C', _, _, cut _ _ _ _, c, h1, h2⟩
  | of q _ ih => intro _ _ _ _ _ _ h c _; exact ih h c (.inl rfl)
  | @wrap q p X X' T V hp _ ih =>
    intro _ _ _ _ _ C' h c o
    rcases o with o | o
    · cases o
    · obtain ⟨C'', P', Z', r, rest⟩ := ih h (C' := (T, p) :: C') (.wrap T c (by cases o; exact hp)) (.inr o)
      exact ⟨C'', P', Z', (cut _ _ _ _).trans r, rest⟩
theorem dec {q} (C) : ∀ {Y W}, E lam (some q) (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CE lam q C C' ∧ E lam (some (ike q C)) Y Y' ∧
    ike q C' = ike q C := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, .refl, .nil, h, rfl⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, r, c, e, _⟩ := ih h
    obtain ⟨C'', P', X', r', c', eP, eX⟩ := pl e rfl c (.inr rfl)
    exact ⟨(P', k) :: C'', X', r.trans r', .same c' eP, eX, rfl⟩

/-! ## Bringing up a part of the ground -/
variable {i : ℕ} (hil : i < lam) (hm : 2 ≤ m (i + 1))
include hil hm
theorem diag {P a R b M C z Y} (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hY : E lam (some i) Y M) :
    ∃ U, (plug ((P, a) :: (pt R b M, b) :: C) (pt z (i + 1) nil) ⟶*
      plug ((P, a) :: (pt R b M, b) :: C) (pt (pt (pt z i U) i U) 0 nil)) ∧ E lam (some i) Y U := by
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
  obtain ⟨U, r, eU⟩ := out (m := m) (CE.wraps (q := i) (A := A2) hil.le fun f hf => (Nat.le_succ i).trans (h.1 f (by simp [hf])))
    ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B)) (X := Y) (X' := pt (pt R b M) b nil) (.wrap R nil ⟨by change i ≤ b; omega, hil.le⟩ hY)
  refine ⟨U, ?_, eU⟩
  have r1 := Step.go (Ok := Bd m) ((P, a) :: (pt R b M, b) :: A2) B z i 1 h
  refine (ReflTransGen.single r1).trans ?_
  have r2 := spare (m := m) (A2 ++ ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B))) (pt R b M) b P a z
  rw [plug_app] at r2
  exact (r2.trans r).trans (dup _ _ _ _)
def Ext : F → F → Prop := ReflTransGen fun a b => ∃ k V, b = pt a k V
omit hil hm in
theorem Ext.e {S P P'} (h : Ext P P') (e : E lam none S P) : E lam none S P' := by
  induction h with
  | refl => exact e
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact .ins k V ih
omit hil hm in
theorem CE.ext {q A P a A' P2} (h : CE lam q A ((P, a) :: A')) (x : Ext P P2) : CE lam q A ((P2, a) :: A') := by
  induction x with
  | refl => exact h
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact ih.grow k V
/-- What is reached at a last leaf of kind `i + 1` far up, from a place where `Y` stands two points below. -/
def Brings (lam : ℕ) (m : ℕ → ℕ∞) (i : ℕ) (X1 : F) (o : Option ℕ) (G : F → F) : Prop :=
  ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E lam (some i) Y M → ∃ P2 X2, Ext P P2 ∧
    ReflTransGen (Step (Bd m)) (plug ((P, a) :: (pt R b M, b) :: C) X1) (plug ((P2, a) :: (pt R b M, b) :: C) (pt X2 0 nil)) ∧
    E lam o (G Y) X2
/-- From a point with something behind it to its contents. -/
theorem deeper {κ X1 T p V G} (hp : i + 1 ≤ p) (ih : Brings lam m i X1 (some κ) G) :
    ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E lam (some i) Y M → ∃ P2 T2 X2, Ext P P2 ∧ Ext T T2 ∧
      (plug ((P, a) :: (pt R b M, b) :: C) (pt (pt T p X1) p V) ⟶*
        plug ((P2, a) :: (pt R b M, b) :: C) (pt (pt (pt T2 p X2) p X2) 0 nil)) ∧ E lam (some κ) (G Y) X2 := by
  intro P a R b M Y C ha hb hY
  obtain ⟨U, r, eU⟩ := diag hil hm (P := P) (R := R) (C := C) (z := pt T p X1) ha hb hY
  obtain ⟨T2, X2, x, r', e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := pt (pt (pt T p X1) i U) i U) ((pt R b M, b) :: C) hp ha
    (.wrap _ _ ⟨le_rfl, hil.le⟩ eU)
  refine ⟨pt P a (pt (pt (pt T p X1) i U) i U), T2, X2, .single ⟨_, _, rfl⟩, x, ?_, e⟩
  refine (erase' (ex_bd m) _ _ _ _).trans ((lower (ex_bd m) _ _ hp).trans (r.trans ?_))
  refine (ReflTransGen.single (.zero P a ((pt R b M, b) :: C) (pt (pt (pt T p X1) i U) i U) 1)).trans ?_
  refine (cut ((pt P a (pt (pt (pt T p X1) i U) i U), a) :: (pt R b M, b) :: C) _ _ _).trans ((cut _ _ _ _).trans (r'.trans ?_))
  exact dup _ _ _ _
/-- A last leaf of kind `i + 1`, however far up, is replaced by a point of kind `i` with `Y` in it, if `Y` stands two points below. -/
theorem claim {o X X'} (h : E lam o X X') : ∀ {A S}, X = plug A (pt S (i + 1) nil) → (∀ f ∈ A, i + 1 ≤ f.2) →
    (∀ κ, o = some κ → i + 1 ≤ κ) → Brings lam m i X' o (fun Y => plug A (pt S i Y)) := by
  induction h with
  | bot X =>
    intro A S h
    have := congrArg dl h; rw [dl_plug] at this; simp [dl] at this
  | ins k V _ ih =>
    intro A S h hA ho P a R b M Y C ha hb hY
    obtain ⟨P2, X2, x, r, e⟩ := ih h hA ho (P := P) (R := R) C ha hb hY
    exact ⟨P2, X2, x, (cut _ _ _ _).trans r, e⟩
  | @pt S0 S0' k Z Z' V h1 h2 _ ih =>
    intro A S h hA _ P a R b M Y C ha hb hY
    rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P0, l⟩, rfl⟩
    · cases h
      obtain ⟨U, r, eU⟩ := diag hil hm (P := P) (R := R) (C := C) (z := S0') ha hb hY
      exact ⟨P, _, .refl, ((cut _ _ _ _).trans (erase' (ex_bd m) _ _ _ _)).trans r, .pt U h1 eU⟩
    · rw [List.concat_eq_append] at hA
      rw [List.concat_eq_append, plug_app] at h
      cases h
      have hl : i + 1 ≤ k := hA (S0, k) (by simp)
      obtain ⟨P2, T2, X2, x, x', r, e⟩ := deeper hil hm (V := V) (T := S0') hl
        (ih rfl (fun f hf => hA f (by simp [hf])) (fun κ hκ => by cases hκ; exact hl)) (P := P) (R := R) C ha hb hY
      refine ⟨P2, _, x, r, ?_⟩
      simp only [List.concat_eq_append, plug_app]
      exact .pt X2 (x'.e h1) e
  | of q _ ih =>
    intro A S h hA _ P a R b M Y C ha hb hY
    obtain ⟨P2, X2, x, r, e⟩ := ih h hA (fun _ h => by cases h) (P := P) (R := R) C ha hb hY
    exact ⟨P2, X2, x, r, .of q e⟩
  | @wrap q p X X' T V hp h2 ih =>
    intro A S h hA ho P a R b M Y C ha hb hY
    obtain ⟨P2, T2, X2, x, _, r, e⟩ := deeper hil hm (V := V) (T := T) ((ho q rfl).trans hp.1) (ih h hA ho) (P := P) (R := R) C ha hb hY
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
theorem short {S S' i A A'} (hS : E lam none S S') (h : CE lam i A A') : ∀ k D q, CE lam q A A' →
    ∃ V, (plug (A' ++ D) (it S' i A' (k + 2)) ⟶* plug D (pt V 0 nil)) ∧ E lam (some q) (plug A (it S i A k)) V := by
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
    obtain ⟨U, r, e⟩ := ih ((S', i) :: (A' ++ D)) i h
    obtain ⟨V, r', e'⟩ := out (m := m) hq D (X := it S i A (k + 1)) (.of _ (.pt U hS e))
    refine ⟨V, ReflTransGen.trans ?_ r', e'⟩
    rw [plug_app] at r
    exact r.trans (dup _ _ _ _)
variable {i : ℕ}
def wk (H : F → F) (A2 : Ctx) (Q : F) : ℕ → F | 0 => Q | k + 1 => H (plug A2 (wk H A2 Q k))
/-- The leaf is too far up; the point behind a point on its way does the work. -/
theorem long (hil : i < lam) {A2 P a R b T p X1 κ} {G H : F → F} {Q q0} (hc : CE lam q0 A2 [(P, a), (R, b)]) (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hp : i + 1 ≤ p)
    (ih : Brings lam m i X1 (some κ) G)
    (hG : ∀ Y T2 X2, Ext T T2 → E lam (some κ) (G Y) X2 → ∀ q ≤ i + 1, E lam (some (ike q A2)) (H Y) (pt (pt T2 p X2) p X2))
    (hQ : ∀ o V, E lam o (plug A2 (H nil)) V → E lam o (plug A2 Q) V) :
    ∀ k D q, q ≤ i + 1 → ∃ V, (plug ([(P, a), (R, b)] ++ D) (it (pt T p X1) i [(P, a), (R, b)] (k + 2)) ⟶* plug D (pt V 0 nil)) ∧
      E lam (some q) (plug A2 (wk H A2 Q k)) V := by
  have core : ∀ D q Y M, q ≤ i + 1 → E lam (some i) Y M → (∀ C, plug C M ⟶* plug C (pt T p X1)) →
      ∃ V, (plug ([(P, a), (R, b)] ++ D) (pt M 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E lam (some q) (plug A2 (H Y)) V := by
    intro D q Y M hq hY hM
    obtain ⟨T2, X2, x, r, e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := M) ((R, b) :: D) hp ha hY
    have hc' : CE lam q A2 [(pt P a M, a), (R, b)] := (hc.rebase (q' := q) (by omega) (by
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
    obtain ⟨U, r, e⟩ := ih' ((pt T p X1, i) :: ([(P, a), (R, b)] ++ D)) i (Nat.le_succ i)
    obtain ⟨V, r', e'⟩ := core D q _ (pt (pt (pt T p X1) i U) i U) hq (.wrap _ _ ⟨le_rfl, hil.le⟩ e) fun C => (cut _ _ _ _).trans (cut _ _ _ _)
    exact ⟨V, (r.trans (dup _ _ _ _)).trans r', e'⟩
theorem it_rec (A1 A2 S i) : ∀ k, plug (A1 ++ A2) (it S i (A1 ++ A2) k) =
    plug A2 (wk (fun Y => plug A1 (pt S i Y)) A2 (plug A1 S) k) := by
  intro k
  induction k with
  | zero => rw [it, plug_app, wk]
  | succ k ih => rw [it, ih, plug_app, wk]
/-- Points of too small a kind that were inserted are taken as new ground. -/
theorem settle (hil : i < lam) {o X X'} (h : E lam o X X') : ∀ {q}, o = some q → E lam (some (i + 1)) X X' ∨
    ∃ W X2, (∀ D, plug D X' ⟶* plug (W ++ D) X2) ∧ CE lam q [] W ∧ (∀ D, ike 0 (W ++ D) ≤ i) ∧ E lam (some (i + 1)) X X2 := by
  induction h with
  | bot => intro _ h; cases h
  | ins => intro _ h; cases h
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
      · have : ∀ {A W}, CE lam q A W → A = [] → CE lam q [] (W ++ [(T, p)]) := by
          intro A W c
          induction c with
          | nil => intro _; exact .wrap T .nil hp
          | same => intro h; cases h
          | wrap T' _ h' ih => intro h; subst h; exact .wrap T' (ih rfl) h'
        exact this c rfl
      · rw [List.append_assoc]; exact l _
/-- **One call of kind `i + 1` is answered.** -/
theorem run (hil : i < lam) (hm : 2 ≤ m (i + 1)) {o X X'} (h : E lam o X X') : ∀ {A1 S}, X = plug A1 (pt S (i + 1) nil) → (∀ f ∈ A1, i + 1 ≤ f.2) →
    ∀ A2 A' D k, CE lam (i + 1) A2 A' → (o = none ∨ o = some (ike (i + 1) A2)) → (∀ f ∈ A2, i + 1 ≤ f.2) → (∀ f ∈ A', i + 1 ≤ f.2) →
    A'.length ≤ 2 → ike 0 D ≤ i →
    ∃ V, (plug (A' ++ D) X' ⟶* plug D (pt V 0 nil)) ∧ E lam (some (i + 1)) (plug (A1 ++ A2) (it S i (A1 ++ A2) k)) V := by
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
  have far : ∀ {A1 S A2 A' D T p V X1 κ A1'} (k : ℕ), CE lam (i + 1) A2 A' → (∀ f ∈ A', i + 1 ≤ f.2) → A'.length ≤ 2 →
      ¬ A'.length + 1 ≤ 2 → ike 0 D ≤ i → i + 1 ≤ p → Brings lam m i X1 (some κ) (fun Y => plug A1' (pt S i Y)) →
      (∀ Y T2 X2, Ext T T2 → E lam (some κ) (plug A1' (pt S i Y)) X2 →
        E lam (some (ike (i + 1) A2)) (plug A1 (pt S i Y)) (pt (pt T2 p X2) p X2)) →
      ∃ V', (plug (A' ++ D) (pt (pt T p X1) p V) ⟶* plug D (pt V' 0 nil)) ∧
        E lam (some (i + 1)) (plug (A1 ++ A2) (it S i (A1 ++ A2) k)) V' := by
    intro A1 S A2 A' D T p V X1 κ A1' k hc hA' l1 l2 hD hp hb hG
    obtain ⟨P, a, R, b, rfl⟩ := two p l1 l2
    obtain ⟨V', r, e⟩ := long hil (Q := plug A1 S) (H := fun Y => plug A1 (pt S i Y)) hc (hA' (P, a) (by simp)) (hA' (R, b) (by simp)) hp hb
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
    intro A1 S h hA A2 A' D k hc _ h2 h3 l hD
    obtain ⟨V, r, e⟩ := ih h hA A2 A' D k hc (.inl rfl) h2 h3 l hD
    exact ⟨V, (cut _ _ _ _).trans r, e⟩
  | @pt S0 S0' l0 Z Z' V h1 hZ ih1 ih =>
    clear ih1
    intro A1 S h hA A2 A' D k hc _ h2 h3 l hD
    rcases List.eq_nil_or_concat A1 with rfl | ⟨A1, ⟨P0, l'⟩, rfl⟩
    · cases h
      obtain ⟨V', r, e⟩ := short (m := m) h1 (hc.rebase hil.le fun f hf => (Nat.le_succ i).trans (h3 f hf)) k D (i + 1) hc
      refine ⟨V', ?_, e⟩
      refine ((cut _ _ _ _).trans (erase' (ex_bd m) _ _ _ _)).trans (ReflTransGen.trans ?_ r)
      exact .single (.go _ _ _ i (k + 2) (bd h3 l hD))
    · rw [List.concat_eq_append] at hA h ⊢
      rw [plug_app] at h
      cases h
      have hl : i + 1 ≤ l0 := hA (S0, l0) (by simp)
      have hA0 : ∀ f ∈ A1, i + 1 ≤ f.2 := fun f hf => hA f (by simp [hf])
      by_cases q : A'.length + 1 ≤ 2
      · obtain ⟨V', r, e⟩ := ih rfl hA0 ((S0, l0) :: A2) ((S0', l0) :: A') D k (.same hc h1) (.inr rfl)
          (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hl, h2 f hf])
          (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hl, h3 f hf]) (by simpa using q) hD
        refine ⟨V', (cut _ _ _ _).trans r, ?_⟩
        rw [List.append_assoc]; exact e
      · refine far k hc h3 l q hD hl (claim hil hm hZ rfl hA0 fun κ hκ => by cases hκ; exact hl) ?_
        intro Y T2 X2 x e
        rw [plug_app]; exact .of _ (.pt X2 (x.e h1) e)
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
    · refine far k hc h3 l q hD hp' (claim hil hm hX h hA fun κ hκ => by cases hκ; exact ike1 h2) ?_
      intro Y T2 X2 _ e
      exact .wrap T2 X2 hp e

/-! ## The simulation -/
theorem rep_e {P P' j S X'} (hP : E lam none P P') (hS : E lam (some j) S X') (k) : E lam none (rep P j S k) (rep P' j X' (2 * k + 1)) := by
  induction k with
  | zero => exact .pt X' hP hS
  | succ k ih => exact .pt X' ih hS
theorem zero_out {q C C'} (h : CE lam q C C') : ∀ {P j B S X'} (k D), C = (P, j) :: B → E lam (some j) S X' →
    ∃ V, (plug (C' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E lam (some q) (plug B (rep P j S k)) V := by
  induction h with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | @same C C' P0 P' j0 c hP ih =>
    intro P j B S X' k D h e
    cases h
    obtain ⟨V, r, e'⟩ := out (m := m) c D (.of _ (rep_e hP e k))
    refine ⟨V, ReflTransGen.trans ?_ r, e'⟩
    exact ((ReflTransGen.single (.zero P' _ (C' ++ D) X' (2 * k + 2))).trans (erase' (ex_bd m) _ _ _ _)).trans
      (lower (ex_bd m) _ _ (Nat.zero_le _))
  | @wrap C C' p T c hp ih =>
    intro P j B S X' k D h e
    subst h
    obtain ⟨V, r, e'⟩ := ih k D rfl (.wrap T X' hp e)
    exact ⟨V, (dup _ _ _ _).trans r, e'⟩
/-- The smaller leaf stops at the parent, the greater one passes the points `A`: this lifts the contents. -/
theorem lifted {S S' i} {A : Ctx} (hS : E lam none S S') (hA : CE lam i [] A) : ∀ k D,
    ∃ X, (plug D (it S' i A (k + 2)) ⟶* plug D (pt X 0 nil)) ∧ E lam none (it S i [] k) X := by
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
    obtain ⟨V, r', e'⟩ := out (m := m) hA ((S', i) :: D) (.of i e)
    refine ⟨pt (pt S' i V) i V, ?_, .pt V hS e'⟩
    rw [plug_app] at r
    exact (r.trans r').trans (dup _ _ _ _)
/-- Each call without a bound is answered with the bounds `m`, and one spare leaf is left. -/
theorem sim {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) {m0 : ℕ → ℕ∞} (h0 : ∀ i ∈ I, i ≤ lam → m0 i = ⊤) (h0' : ∀ i ∉ I, i ≤ lam → m0 i = 0) (h1 : m0 (lam + 1) = 1) (h1' : m (lam + 1) = 1)
    (h2 : ∀ i, lam + 1 < i → m0 i = 0) (h2' : ∀ i, lam + 1 < i → m i = 0) {w v w'} (h : Step (Bd m0) w v) (e : E lam (some 0) w w') :
    ∃ V, (w' ⟶* pt V 0 nil) ∧ E lam (some 0) v V := by
  cases h with
  | top =>
    obtain ⟨C', S', Z', r, c, eS, _⟩ := pl (m := m) e rfl .nil (.inr rfl)
    obtain ⟨V, r', e'⟩ := out (m := m) c [] (.of _ eS)
    rw [List.append_nil] at r'
    exact ⟨V, (r.trans (erase' (ex_bd m) _ _ _ _)).trans r', e'⟩
  | zero P j B S k =>
    obtain ⟨C', Y', r, c, eY, _⟩ := dec (m := m) _ e
    obtain ⟨C'', S', Z', r1, c', eS, _⟩ := pl (m := m) eY rfl c (.inr rfl)
    obtain ⟨V, r', e'⟩ := zero_out (m := m) c' k [] rfl (.of _ eS)
    rw [List.append_nil] at r'
    exact ⟨V, ((r.trans r1).trans (erase' (ex_bd m) _ _ _ _)).trans r', e'⟩
  | go A B S i k h =>
    rw [plug_app] at e ⊢
    have stay : A = [] → ∃ V, (w' ⟶* pt V 0 nil) ∧ E lam (some 0) (plug B (plug A (it S i A k))) V := by
      rintro rfl
      obtain ⟨C', Y', r, c, eY, hk⟩ := dec (m := m) _ e
      obtain ⟨C'', S', Z', r1, c', eS, _⟩ := pl (m := m) eY rfl c (.inr rfl)
      obtain ⟨A', B', rfl, hb⟩ := ex_bd m (i + 1) C''
      have hw : CE lam i [] A' := by
        rcases Nat.lt_or_ge lam i with c | c
        · have := hb.2.1; rw [h2' _ (by omega)] at this
          rw [List.length_eq_zero_iff.1 (by exact_mod_cast nonpos_iff_eq_zero.1 this : A'.length = 0)]; exact .nil
        · exact CE.wraps c fun f hf => (Nat.le_succ i).trans (hb.1 f hf)
      obtain ⟨X, r2, e2⟩ := lifted (m := m) (i := i) eS hw k (A' ++ B')
      obtain ⟨V, r3, e3⟩ := out (m := m) c' [] (.of _ e2)
      rw [List.append_nil] at r3
      exact ⟨V, ((((r.trans r1).trans (erase' (ex_bd m) _ _ _ _)).tail (.go A' B' S' i (k + 2) hb)).trans r2).trans r3, e3⟩
    rcases lt_trichotomy i lam with hil | rfl | hil
    · by_cases q : i + 1 ∈ I
      · obtain ⟨C', Y', r, c, eY, hk⟩ := dec (m := m) _ e
        have hB : ike 0 B ≤ i := by
          cases B with
          | nil => exact Nat.zero_le _
          | cons f B =>
            by_contra c
            have c : i + 1 ≤ f.2 := by change ¬ f.2 ≤ i at c; omega
            have := h.2.2 f B rfl c; rw [h0 _ q hil] at this; simp at this
        obtain ⟨W, X2, r1, c1, hW, e2⟩ : ∃ W X2, (∀ D, plug D Y' ⟶* plug (W ++ D) X2) ∧ CE lam (ike 0 B) [] W ∧ ike 0 (W ++ C') ≤ i ∧
            E lam (some (i + 1)) (plug A (pt S (i + 1) nil)) X2 := by
          rcases settle (m := m) (i := i) hil eY rfl with h1 | ⟨W, X2, r, c, l, e⟩
          · exact ⟨[], Y', fun D => .refl, .nil, by rw [List.nil_append, hk]; exact hB, h1⟩
          · exact ⟨W, X2, r, c, l C', e⟩
        obtain ⟨V, r2, e3⟩ := run hil (hI _ q) e2 rfl h.1 [] [] (W ++ C') k .nil (.inr rfl) (by simp) (by simp) (by simp) hW
        rw [List.append_nil] at e3
        obtain ⟨V2, r3, e4⟩ := out (m := m) c1 C' (e3.down rfl (hB.trans (Nat.le_succ i)))
        obtain ⟨V3, r4, e5⟩ := out (m := m) c [] e4
        rw [List.append_nil] at r4
        exact ⟨V3, (((r.trans (r1 C')).trans r2).trans r3).trans r4, e5⟩
      · refine stay (List.length_eq_zero_iff.1 ?_)
        have := h.2.1; rw [h0' _ q hil] at this
        exact_mod_cast nonpos_iff_eq_zero.1 this
    · have l1 : A.length ≤ 1 := by have := h.2.1; rw [h1] at this; exact_mod_cast this
      match A, h, l1, e, stay with
      | [], _, _, _, stay => exact stay rfl
      | [(P, a)], h, _, e, _ =>
        have ha : i + 1 ≤ a := h.1 (P, a) (by simp)
        obtain ⟨C', Y', r, c, eY, _⟩ := dec (m := m) ((P, a) :: B) (Y := pt S (i + 1) nil) e
        obtain ⟨C'', S', Z', r1, c', eS, _⟩ := pl (m := m) eY rfl c (.inr rfl)
        cases c' with
        | wrap T c' hp => have : a ≤ i := hp.2; omega
        | @same _ C3 _ P' _ c' hP =>
          have hc : ∀ q, CE i q [(P, a)] [(P', a)] := fun q => .same .nil hP
          obtain ⟨V, r2, e2⟩ := short (m := m) eS (hc i) k C3 (ike 0 B) (hc _)
          obtain ⟨V3, r3, e3⟩ := out (m := m) c' [] e2
          rw [List.append_nil] at r3
          have call : Step (Bd m) (plug ([(P', a)] ++ C3) (pt S' (i + 1) nil)) (plug ([(P', a)] ++ C3) (it S' i [(P', a)] (k + 2))) :=
            .go _ _ _ i (k + 2) ⟨by simpa using ha, by rw [h1']; simp, fun _ _ _ _ => by rw [h1']; simp⟩
          exact ⟨V3, ((((r.trans r1).trans (erase' (ex_bd m) _ _ _ _)).tail call).trans r2).trans r3, e3⟩
    · refine stay (List.length_eq_zero_iff.1 ?_)
      have := h.2.1; rw [h2 _ (by omega)] at this
      exact_mod_cast nonpos_iff_eq_zero.1 this
end way

/-! ## The ranks -/
variable {m : ℕ → ℕ∞} {lam : ℕ}
/-- From below: the kinds in I ⊆ {1, …, lam} may have finite bounds from 2 on, the kind lam + 1 has the bound 1, all later ones the bound 0. -/
theorem start_ge {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) {m0 : ℕ → ℕ∞} (h0 : ∀ i ∈ I, i ≤ lam → m0 i = ⊤) (h0' : ∀ i ∉ I, i ≤ lam → m0 i = 0) (h1 : m0 (lam + 1) = 1) (h1' : m (lam + 1) = 1)
    (h2 : ∀ i, lam + 1 < i → m0 i = 0) (h2' : ∀ i, lam + 1 < i → m i = 0) (t : ℕ) : (ends_bd m0 (RoadFootTwoAll.start t)).rank ≤ (ends_bd m (RoadFootTwoAll.start t)).rank := by
  have key : ∀ {w} (a : Acc (Dn (Bd m0)) w), ∀ {w'}, E lam (some 0) w w' → ∀ b : Acc (Dn (Bd m)) w', a.rank ≤ b.rank := by
    intro w a
    induction a with
    | intro w a ih =>
      intro w' e b
      rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      obtain ⟨V, r, e'⟩ := sim hI h0 h0' h1 h1' h2 h2' s e
      obtain ⟨b', l⟩ := rank_trans b (TransGen.tail' r (.top V))
      exact (ih v s e' b').trans_lt l
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
  obtain ⟨V, r, e⟩ := short (m := m) (lam := lam) (S := nil) (S' := nil) (i := t) (.bot _) .nil k [(nil, 0)] 0 .nil
  have b0 : Bd m (t + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have u : TransGen (Step (Bd m)) (RoadFootTwoAll.start t) (pt (pt nil 0 V) 0 V) :=
    TransGen.trans_left (.single (.go [] [(nil, 0)] nil t (k + 2) b0)) (r.trans ((dup nil 0 [] V).tail (.top _)))
  obtain ⟨c, l⟩ := rank_trans (ends_bd m _) u
  exact (key _ (.of _ (.pt V (.bot _) e)) c).trans_lt l

/-- **Exactly one bound 1 behind the last bound from 2 on.** `lam` is the last kind with a bound from 2 on, finite or not (0 if there is none); nothing is asked of the kinds below.
Behind it only the kind p + 1 has the bound 1, all others the bound 0, e of them behind p + 1. The word 0 (p + e + 3) has the rank of the written term D_0 (Ω^(Ω · (1 + e))), Ω = D_(l+1) 0,
l the number of bounds from 2 on, read as a word without bounds. -/
theorem size_two {p e : ℕ} (hp : lam ≤ p) (h0 : lam = 0 ∨ 2 ≤ m lam) (h1 : m (p + 1) = 1) (h2 : ∀ i, lam < i → i ≤ p + 1 + e → i ≠ p + 1 → m i = 0) :
    (ends_bd m (RoadFootTwoAll.start (p + 1 + e))).rank = (ends (RoadFootTermRank.word (RoadFootOnesSize.term (RoadFootReachCount.lv (RoadFootRule.big m) lam) 1 e))).rank := by
  classical
  have n1 : ∀ {m' : ℕ → ℕ∞}, m' (p + 1) = 1 → (∀ i, lam < i → i ≤ p → m' i = 0) → RoadFootOnesSize.nu lam m' (p + 1) = 1 := fun {m'} h h' => by
    have : ∀ j, lam ≤ j → j ≤ p → RoadFootOnesSize.nu lam m' j = 0 := fun j a => by
      induction j, a using Nat.le_induction with
      | base => exact fun _ => (RoadFootOnesSize.nu_nu _ _).z lam le_rfl
      | succ j a ih => exact fun q => by rw [RoadFootOnesSize.nu_no (by rw [h' _ (by omega) q]; exact zero_ne_one), ih (by omega)]
    rw [RoadFootOnesSize.nu_one hp h, this p hp le_rfl]
  have h01 : ∀ i, lam < i → i ≤ p + 1 → m i = 0 ∨ m i = 1 := fun i a b => by
    by_cases c : i = p + 1
    · exact .inr (c ▸ h1)
    · exact .inl (h2 i a (by omega) c)
  refine le_antisymm ?_ ?_
  · have := RoadFootAllSize.upper_one (m := m) (lam := lam) (p := p) (e := e) hp h0 h01 h1 fun i a b => h2 i (by omega) b (by omega)
    rwa [n1 h1 fun i a b => h2 i a (by omega) (by omega)] at this
  · let I : Set ℕ := {i | i ≤ lam ∧ 2 ≤ m i}
    let m1 : ℕ → ℕ∞ := fun i => if i ≤ p + 1 + e then m i else 0
    let m0 : ℕ → ℕ∞ := fun i => if i ∈ I then ⊤ else if i = p + 1 then 1 else 0
    have hI : ∀ {i}, i ∈ I → i ≤ lam := fun h => h.1
    have g1 : m0 (p + 1) = 1 := (if_neg fun h => by have := hI h; omega).trans (if_pos rfl)
    have g0 : ∀ i, i ∉ I → i ≠ p + 1 → m0 i = 0 := fun i a b => (if_neg a).trans (if_neg b)
    rw [RoadFootOnesSize.start_congr (m := m) (m' := m1) fun i _ b => (if_pos b).symm]
    refine le_trans ?_ (start_ge (m := m1) (m0 := m0) (lam := p) (I := I) (fun i h => by have := hI h; rw [show m1 i = m i from if_pos (by omega)]; exact h.2) (fun i a _ => if_pos a)
      (fun i a b => g0 i a (by omega)) g1 ((if_pos (by omega)).trans h1) (fun i a => g0 i (fun h => by have := hI h; omega) (by omega)) (fun i a => by
        by_cases c : i ≤ p + 1 + e
        · exact (if_pos c).trans (h2 i (by omega) c (by omega))
        · exact if_neg c) _)
    have := RoadFootAllSize.lower_one (m := m0) (lam := lam) (p := p) (e := e) hp (fun i _ b => by
      by_cases c : i ∈ I
      · exact .inr (.inr (if_pos c))
      · exact .inl (g0 i c (by omega))) (fun i a b => by
      by_cases c : i = p + 1
      · exact .inr (c ▸ g1)
      · exact .inl (g0 i (fun h => by have := hI h; omega) c)) g1 fun i a b => g0 i (fun h => by have := hI h; omega) (by omega)
    rw [n1 g1 fun i a b => g0 i (fun h => by have := hI h; omega) (by omega)] at this
    have c : ∀ k ≤ lam, RoadFootReachCount.lv (RoadFootRule.big m0) k = RoadFootReachCount.lv (RoadFootRule.big m) k := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro q
        by_cases c : k + 1 ∈ RoadFootRule.big m
        · have c' : k + 1 ∈ RoadFootRule.big m0 := by
            change 2 ≤ m0 (k + 1); rw [show m0 (k + 1) = ⊤ from if_pos ⟨q, c⟩]; exact le_top
          rw [RoadFootReachCount.lv_in _ c, RoadFootReachCount.lv_in _ c', ih (by omega)]
        · have c' : k + 1 ∉ RoadFootRule.big m0 := by
            change ¬ 2 ≤ m0 (k + 1); rw [g0 _ (fun h => c h.2) (by omega)]; simp
          rw [RoadFootReachCount.lv_out _ c, RoadFootReachCount.lv_out _ c', ih (by omega)]
    rw [c lam le_rfl] at this
    exact this
end LogicUnity.CrossRepo.RoadFootTwoOne
