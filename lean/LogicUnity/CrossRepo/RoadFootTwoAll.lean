import LogicUnity.CrossRepo.RoadFootTwoEnough
import LogicUnity.CrossRepo.RoadFootReachEnds

/-!
# Two points of reach are enough, for all jumps

General system, one row of letters, changed at the end only (`RoadFootReachMono`). A last leaf of kind `i ≥ 1` (jump `i + 1`) passes over
at most `m i` points of kind at least `i`.

* `start_rank`, `start_rank'`: if each `m i` is 0 or at least 2, then the word 0 N has the same rank as in the system in which the kinds
  with `m i = 0` stop at the parent and all others have no bound. So all bounds from 2 on, finite or not, give the same.
* `start_less`: less reach, no greater rank, for the words 0 N and such greater bounds.
* `start_ge`, `count_ge`: the estimates from below hold whatever the other kinds do, also with bounds 1.
* `count_two`: only the number of kinds with a bound of at least 2 counts (`RoadFootReachCount.count` for these bounds).

*The order* `E`: behind each point of the smaller word there stands in the greater one another point of the same kind; and contents may
stand above new points of at least their kind. *The reason* (`diag`, `claim`): let a leaf stand too far up to reach the ground. The point
behind the third point of its way, made a leaf, does reach it, and brings up a part `Y` of the ground. After one copy `Y` stands two
points below the next leaf farther up, which therefore reaches it, and so on to the leaf in question. All that was lost behind the
points of the way is restored by one spare leaf of kind 0 (`out`). The bound 1 is not enough: there `Y` would have to stand one point
below. Only calls are used, no comparison of ranks in the bounded system.
-/

namespace LogicUnity.CrossRepo.RoadFootTwoAll
open Relation RoadFootReachMono RoadFootReachMono.F
open RoadFootReachCount (ex_bd)
open RoadFootTwoEnough (some_leaf lk dl lk_plug dl_plug le_of_lt)

/-! ## The order -/
/-- `E none X X'`: `X'` comes from `X` by inserting points, and **behind each point of `X` there stands in `X'` one more point of the
same kind**, with any contents. `E (some q) X X'`, for contents of a point of kind `q`: moreover all of it may stand above new points
of kind at least `q`, also with one more point behind. -/
inductive E : Option ℕ → F → F → Prop
  | bot (X) : E none nil X
  | ins {S S'} (k V) : E none S S' → E none S (pt S' k V)
  | pt {S S' k Z Z'} (V) : E none S S' → E (some k) Z Z' → E none (pt S k Z) (pt (pt S' k Z') k V)
  | of {X X'} (q) : E none X X' → E (some q) X X'
  | wrap {q p X X'} (T V) : q ≤ p → E (some q) X X' → E (some q) X (pt (pt T p X') p V)
theorem E.down {o X X'} (h : E o X X') : ∀ {q q'}, o = some q → q' ≤ q → E (some q') X X' := by
  induction h with
  | bot X => intro _ _ h; cases h
  | ins => intro _ _ h; cases h
  | pt => intro _ _ h; cases h
  | of q h _ => intro _ q' _ _; exact .of q' h
  | wrap T V hp _ ih => intro _ _ h l; cases h; exact .wrap T V (l.trans hp) (ih rfl l)
theorem E.low {o X X'} (h : E o X X') : ∀ {A S i Y}, X = plug A (F.pt S i Y) → E o (plug A S) X' := by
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
inductive CE (q : ℕ) : Ctx → Ctx → Prop
  | nil : CE q [] []
  | same {C C' P P' k} : CE q C C' → E none P P' → CE q ((P, k) :: C) ((P', k) :: C')
  | wrap {C C' p} (T) : CE q C C' → ike q C ≤ p → CE q C ((T, p) :: C')
theorem CE.wraps {q A} (h : ∀ f ∈ A, q ≤ f.2) : CE q [] A := by
  induction A with
  | nil => exact .nil
  | cons f A ih => exact .wrap f.1 (ih fun g hg => h g (by simp [hg])) (h f (by simp))
theorem CE.rebase {q q' A A'} (h : CE q A A') (h' : ∀ f ∈ A', q' ≤ f.2) : CE q' A A' := by
  induction h with
  | nil => exact .nil
  | same _ hP ih => exact .same (ih fun g hg => h' g (by simp [hg])) hP
  | @wrap C C' p T _ hp ih =>
    refine .wrap T (ih fun g hg => h' g (by simp [hg])) ?_
    cases C with
    | nil => exact h' (T, p) (by simp)
    | cons f C => exact hp
theorem CE.grow {q A P a A'} (h : CE q A ((P, a) :: A')) (k V) : CE q A ((pt P k V, a) :: A') := by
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
theorem out {q A A'} (h : CE q A A') : ∀ {X X'} (D), E (some (ike q A)) X X' →
    ∃ V, (plug (A' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E (some q) (plug A X) V := by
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
theorem pl {o W X'} (h : E o W X') : ∀ {P k X q C C'}, W = pt P k X → CE q C C' → (o = none ∨ o = some (ike q C)) →
    ∃ C'' P' Z', (plug C' X' ⟶* plug C'' (pt P' k Z')) ∧ CE q C C'' ∧ E none P P' ∧ E (some k) X Z' := by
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
theorem dec {q} (C) : ∀ {Y W}, E (some q) (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CE q C C' ∧ E (some (ike q C)) Y Y' ∧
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
variable {i : ℕ} (hm : 2 ≤ m (i + 1))
include hm
theorem diag {P a R b M C z Y} (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hY : E (some i) Y M) :
    ∃ U, (plug ((P, a) :: (pt R b M, b) :: C) (pt z (i + 1) nil) ⟶*
      plug ((P, a) :: (pt R b M, b) :: C) (pt (pt (pt z i U) i U) 0 nil)) ∧ E (some i) Y U := by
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
  obtain ⟨U, r, eU⟩ := out (m := m) (CE.wraps (q := i) (A := A2) fun f hf => (Nat.le_succ i).trans (h.1 f (by simp [hf])))
    ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B)) (X := Y) (X' := pt (pt R b M) b nil) (.wrap R nil (by change i ≤ b; omega) hY)
  refine ⟨U, ?_, eU⟩
  have r1 := Step.go (Ok := Bd m) ((P, a) :: (pt R b M, b) :: A2) B z i 1 h
  refine (ReflTransGen.single r1).trans ?_
  have r2 := spare (m := m) (A2 ++ ((z, i) :: (P, a) :: (pt R b M, b) :: (A2 ++ B))) (pt R b M) b P a z
  rw [plug_app] at r2
  exact (r2.trans r).trans (dup _ _ _ _)
def Ext : F → F → Prop := ReflTransGen fun a b => ∃ k V, b = pt a k V
omit hm in
theorem Ext.e {S P P'} (h : Ext P P') (e : E none S P) : E none S P' := by
  induction h with
  | refl => exact e
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact .ins k V ih
omit hm in
theorem CE.ext {q A P a A' P2} (h : CE q A ((P, a) :: A')) (x : Ext P P2) : CE q A ((P2, a) :: A') := by
  induction x with
  | refl => exact h
  | tail _ h ih => obtain ⟨k, V, rfl⟩ := h; exact ih.grow k V
/-- What is reached at a last leaf of kind `i + 1` far up, from a place where `Y` stands two points below. -/
def Brings (m : ℕ → ℕ∞) (i : ℕ) (X1 : F) (o : Option ℕ) (G : F → F) : Prop :=
  ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E (some i) Y M → ∃ P2 X2, Ext P P2 ∧
    ReflTransGen (Step (Bd m)) (plug ((P, a) :: (pt R b M, b) :: C) X1) (plug ((P2, a) :: (pt R b M, b) :: C) (pt X2 0 nil)) ∧
    E o (G Y) X2
/-- From a point with something behind it to its contents. -/
theorem deeper {κ X1 T p V G} (hp : i + 1 ≤ p) (ih : Brings m i X1 (some κ) G) :
    ∀ {P a R b M Y} C, i + 1 ≤ a → i + 1 ≤ b → E (some i) Y M → ∃ P2 T2 X2, Ext P P2 ∧ Ext T T2 ∧
      (plug ((P, a) :: (pt R b M, b) :: C) (pt (pt T p X1) p V) ⟶*
        plug ((P2, a) :: (pt R b M, b) :: C) (pt (pt (pt T2 p X2) p X2) 0 nil)) ∧ E (some κ) (G Y) X2 := by
  intro P a R b M Y C ha hb hY
  obtain ⟨U, r, eU⟩ := diag hm (P := P) (R := R) (C := C) (z := pt T p X1) ha hb hY
  obtain ⟨T2, X2, x, r', e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := pt (pt (pt T p X1) i U) i U) ((pt R b M, b) :: C) hp ha
    (.wrap _ _ le_rfl eU)
  refine ⟨pt P a (pt (pt (pt T p X1) i U) i U), T2, X2, .single ⟨_, _, rfl⟩, x, ?_, e⟩
  refine (erase' (ex_bd m) _ _ _ _).trans ((lower (ex_bd m) _ _ hp).trans (r.trans ?_))
  refine (ReflTransGen.single (.zero P a ((pt R b M, b) :: C) (pt (pt (pt T p X1) i U) i U) 1)).trans ?_
  refine (cut ((pt P a (pt (pt (pt T p X1) i U) i U), a) :: (pt R b M, b) :: C) _ _ _).trans ((cut _ _ _ _).trans (r'.trans ?_))
  exact dup _ _ _ _
/-- A last leaf of kind `i + 1`, however far up, is replaced by a point of kind `i` with `Y` in it, if `Y` stands two points below. -/
theorem claim {o X X'} (h : E o X X') : ∀ {A S}, X = plug A (pt S (i + 1) nil) → (∀ f ∈ A, i + 1 ≤ f.2) →
    (∀ κ, o = some κ → i + 1 ≤ κ) → Brings m i X' o (fun Y => plug A (pt S i Y)) := by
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
      obtain ⟨U, r, eU⟩ := diag hm (P := P) (R := R) (C := C) (z := S0') ha hb hY
      exact ⟨P, _, .refl, ((cut _ _ _ _).trans (erase' (ex_bd m) _ _ _ _)).trans r, .pt U h1 eU⟩
    · rw [List.concat_eq_append] at hA
      rw [List.concat_eq_append, plug_app] at h
      cases h
      have hl : i + 1 ≤ k := hA (S0, k) (by simp)
      obtain ⟨P2, T2, X2, x, x', r, e⟩ := deeper hm (V := V) (T := S0') hl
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
    obtain ⟨P2, T2, X2, x, _, r, e⟩ := deeper hm (V := V) (T := T) ((ho q rfl).trans hp) (ih h hA ho) (P := P) (R := R) C ha hb hY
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
theorem short {S S' i A A' q0} (hS : E none S S') (h : CE q0 A A') (hA : ∀ f ∈ A', i ≤ f.2) : ∀ k D q, (∀ f ∈ A', q ≤ f.2) →
    ∃ V, (plug (A' ++ D) (it S' i A' (k + 2)) ⟶* plug D (pt V 0 nil)) ∧ E (some q) (plug A (it S i A k)) V := by
  intro k
  induction k with
  | zero =>
    intro D q hq
    obtain ⟨V, r, e⟩ := out (m := m) (h.rebase hq) D (X := S) (X' := pt S' i nil) (.of _ (.ins _ _ hS))
    obtain ⟨N1, l1, N2, hN⟩ := plug_pt A' S' i (plug A' S')
    refine ⟨V, ReflTransGen.trans ?_ r, e⟩
    change plug (A' ++ D) (pt S' i (plug A' (pt S' i (plug A' S')))) ⟶* _
    rw [hN]; exact spare _ _ _ _ _ _
  | succ k ih =>
    intro D q hq
    obtain ⟨U, r, e⟩ := ih ((S', i) :: (A' ++ D)) i hA
    obtain ⟨V, r', e'⟩ := out (m := m) (h.rebase hq) D (X := it S i A (k + 1)) (.of _ (.pt U hS e))
    refine ⟨V, ReflTransGen.trans ?_ r', e'⟩
    rw [plug_app] at r
    exact r.trans (dup _ _ _ _)
variable {i : ℕ}
def wk (H : F → F) (A2 : Ctx) (Q : F) : ℕ → F | 0 => Q | k + 1 => H (plug A2 (wk H A2 Q k))
/-- The leaf is too far up; the point behind a point on its way does the work. -/
theorem long {A2 P a R b T p X1 κ} {G H : F → F} {Q q0} (hc : CE q0 A2 [(P, a), (R, b)]) (ha : i + 1 ≤ a) (hb : i + 1 ≤ b) (hp : i + 1 ≤ p)
    (ih : Brings m i X1 (some κ) G)
    (hG : ∀ Y T2 X2, Ext T T2 → E (some κ) (G Y) X2 → ∀ q ≤ i + 1, E (some (ike q A2)) (H Y) (pt (pt T2 p X2) p X2))
    (hQ : ∀ o V, E o (plug A2 (H nil)) V → E o (plug A2 Q) V) :
    ∀ k D q, q ≤ i + 1 → ∃ V, (plug ([(P, a), (R, b)] ++ D) (it (pt T p X1) i [(P, a), (R, b)] (k + 2)) ⟶* plug D (pt V 0 nil)) ∧
      E (some q) (plug A2 (wk H A2 Q k)) V := by
  have core : ∀ D q Y M, q ≤ i + 1 → E (some i) Y M → (∀ C, plug C M ⟶* plug C (pt T p X1)) →
      ∃ V, (plug ([(P, a), (R, b)] ++ D) (pt M 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E (some q) (plug A2 (H Y)) V := by
    intro D q Y M hq hY hM
    obtain ⟨T2, X2, x, r, e⟩ := ih (P := T) (a := p) (R := P) (b := a) (M := M) ((R, b) :: D) hp ha hY
    have hc' : CE q A2 [(pt P a M, a), (R, b)] := (hc.rebase (q' := q) (by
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
    obtain ⟨V, r', e'⟩ := core D q _ (pt (pt (pt T p X1) i U) i U) hq (.wrap _ _ le_rfl e) fun C => (cut _ _ _ _).trans (cut _ _ _ _)
    exact ⟨V, (r.trans (dup _ _ _ _)).trans r', e'⟩
theorem it_rec (A1 A2 S i) : ∀ k, plug (A1 ++ A2) (it S i (A1 ++ A2) k) =
    plug A2 (wk (fun Y => plug A1 (pt S i Y)) A2 (plug A1 S) k) := by
  intro k
  induction k with
  | zero => rw [it, plug_app, wk]
  | succ k ih => rw [it, ih, plug_app, wk]
/-- Points of too small a kind that were inserted are taken as new ground. -/
theorem settle {o X X'} (h : E o X X') : ∀ {q}, o = some q → E (some (i + 1)) X X' ∨
    ∃ W X2, (∀ D, plug D X' ⟶* plug (W ++ D) X2) ∧ CE q [] W ∧ (∀ D, ike 0 (W ++ D) ≤ i) ∧ E (some (i + 1)) X X2 := by
  induction h with
  | bot => intro _ h; cases h
  | ins => intro _ h; cases h
  | pt => intro _ h; cases h
  | of q h _ => intro _ _; exact .inl (.of _ h)
  | @wrap q p X X' T V hp h ih =>
    intro _ o; cases o
    rcases ih rfl with h1 | ⟨W, X2, r, c, l, e⟩
    · by_cases hpi : i + 1 ≤ p
      · exact .inl (.wrap T V hpi h1)
      · exact .inr ⟨[(T, p)], X', fun D => cut _ _ _ _, .wrap T .nil hp, fun D => by change p ≤ i; omega, h1⟩
    · refine .inr ⟨W ++ [(T, p)], X2, fun D => (cut _ _ _ _).trans ?_, ?_, fun D => ?_, e⟩
      · rw [List.append_assoc]; exact r ((T, p) :: D)
      · have : ∀ {A W}, CE q A W → A = [] → CE q [] (W ++ [(T, p)]) := by
          intro A W c
          induction c with
          | nil => intro _; exact .wrap T .nil hp
          | same => intro h; cases h
          | wrap T' _ h' ih => intro h; subst h; exact .wrap T' (ih rfl) h'
        exact this c rfl
      · rw [List.append_assoc]; exact l _
/-- **One call of kind `i + 1` is answered.** -/
theorem run (hm : 2 ≤ m (i + 1)) {o X X'} (h : E o X X') : ∀ {A1 S}, X = plug A1 (pt S (i + 1) nil) → (∀ f ∈ A1, i + 1 ≤ f.2) →
    ∀ A2 A' D k, CE (i + 1) A2 A' → (o = none ∨ o = some (ike (i + 1) A2)) → (∀ f ∈ A2, i + 1 ≤ f.2) → (∀ f ∈ A', i + 1 ≤ f.2) →
    A'.length ≤ 2 → ike 0 D ≤ i →
    ∃ V, (plug (A' ++ D) X' ⟶* plug D (pt V 0 nil)) ∧ E (some (i + 1)) (plug (A1 ++ A2) (it S i (A1 ++ A2) k)) V := by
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
  have far : ∀ {A1 S A2 A' D T p V X1 κ A1'} (k : ℕ), CE (i + 1) A2 A' → (∀ f ∈ A', i + 1 ≤ f.2) → A'.length ≤ 2 →
      ¬ A'.length + 1 ≤ 2 → ike 0 D ≤ i → i + 1 ≤ p → Brings m i X1 (some κ) (fun Y => plug A1' (pt S i Y)) →
      (∀ Y T2 X2, Ext T T2 → E (some κ) (plug A1' (pt S i Y)) X2 →
        E (some (ike (i + 1) A2)) (plug A1 (pt S i Y)) (pt (pt T2 p X2) p X2)) →
      ∃ V', (plug (A' ++ D) (pt (pt T p X1) p V) ⟶* plug D (pt V' 0 nil)) ∧
        E (some (i + 1)) (plug (A1 ++ A2) (it S i (A1 ++ A2) k)) V' := by
    intro A1 S A2 A' D T p V X1 κ A1' k hc hA' l1 l2 hD hp hb hG
    obtain ⟨P, a, R, b, rfl⟩ := two p l1 l2
    obtain ⟨V', r, e⟩ := long (Q := plug A1 S) (H := fun Y => plug A1 (pt S i Y)) hc (hA' (P, a) (by simp)) (hA' (R, b) (by simp)) hp hb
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
      obtain ⟨V', r, e⟩ := short (m := m) h1 hc (fun f hf => (Nat.le_succ i).trans (h3 f hf)) k D (i + 1) h3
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
      · refine far k hc h3 l q hD hl (claim hm hZ rfl hA0 fun κ hκ => by cases hκ; exact hl) ?_
        intro Y T2 X2 x e
        rw [plug_app]; exact .of _ (.pt X2 (x.e h1) e)
  | of q _ ih =>
    intro A1 S h hA A2 A' D k hc _ h2 h3 l hD
    exact ih h hA A2 A' D k hc (.inl rfl) h2 h3 l hD
  | @wrap q p X X' T V hp hX ih =>
    intro A1 S h hA A2 A' D k hc o h2 h3 l hD
    obtain rfl : q = ike (i + 1) A2 := by rcases o with o | o <;> cases o; rfl
    have hp' : i + 1 ≤ p := (ike1 h2).trans hp
    by_cases q : A'.length + 1 ≤ 2
    · obtain ⟨V', r, e⟩ := ih h hA A2 ((T, p) :: A') D k (.wrap T hc hp) (.inr rfl) h2
        (by intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exacts [hp', h3 f hf]) (by simpa using q) hD
      exact ⟨V', (cut _ _ _ _).trans r, e⟩
    · refine far k hc h3 l q hD hp' (claim hm hX h hA fun κ hκ => by cases hκ; exact ike1 h2) ?_
      intro Y T2 X2 _ e
      exact .wrap T2 X2 hp e

/-! ## The simulation -/
theorem rep_e {P P' j S X'} (hP : E none P P') (hS : E (some j) S X') (k) : E none (rep P j S k) (rep P' j X' (2 * k + 1)) := by
  induction k with
  | zero => exact .pt X' hP hS
  | succ k ih => exact .pt X' ih hS
theorem zero_out {q C C'} (h : CE q C C') : ∀ {P j B S X'} (k D), C = (P, j) :: B → E (some j) S X' →
    ∃ V, (plug (C' ++ D) (pt X' 0 nil) ⟶* plug D (pt V 0 nil)) ∧ E (some q) (plug B (rep P j S k)) V := by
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
theorem lifted {S S' i} {A : Ctx} (hS : E none S S') (hA : ∀ f ∈ A, i ≤ f.2) : ∀ k D,
    ∃ X, (plug D (it S' i A (k + 2)) ⟶* plug D (pt X 0 nil)) ∧ E none (it S i [] k) X := by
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
    obtain ⟨V, r', e'⟩ := out (m := m) (CE.wraps hA) ((S', i) :: D) (.of i e)
    refine ⟨pt (pt S' i V) i V, ?_, .pt V hS e'⟩
    rw [plug_app] at r
    exact (r.trans r').trans (dup _ _ _ _)
/-- Each call without a bound is answered with the bounds `m`, and one spare leaf is left. -/
theorem sim {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) {w v w'} (h : Step (Max I) w v) (e : E (some 0) w w') :
    ∃ V, (w' ⟶* pt V 0 nil) ∧ E (some 0) v V := by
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
    obtain ⟨C', Y', r, c, eY, hk⟩ := dec (m := m) _ e
    by_cases q : i + 1 ∈ I
    · have hB : ike 0 B ≤ i := by
        cases B with
        | nil => exact Nat.zero_le _
        | cons f B => exact Nat.lt_succ_iff.1 ((h.2 q).2 f B rfl)
      obtain ⟨W, X2, r1, c1, hW, e2⟩ : ∃ W X2, (∀ D, plug D Y' ⟶* plug (W ++ D) X2) ∧ CE (ike 0 B) [] W ∧ ike 0 (W ++ C') ≤ i ∧
          E (some (i + 1)) (plug A (pt S (i + 1) nil)) X2 := by
        rcases settle (m := m) (i := i) eY rfl with h1 | ⟨W, X2, r, c, l, e⟩
        · exact ⟨[], Y', fun D => .refl, .nil, by rw [List.nil_append, hk]; exact hB, h1⟩
        · exact ⟨W, X2, r, c, l C', e⟩
      obtain ⟨V, r2, e3⟩ := run (hI _ q) e2 rfl (h.2 q).1 [] [] (W ++ C') k .nil (.inr rfl) (by simp) (by simp) (by simp) hW
      rw [List.append_nil] at e3
      obtain ⟨V2, r3, e4⟩ := out (m := m) c1 C' (e3.down rfl (hB.trans (Nat.le_succ i)))
      obtain ⟨V3, r4, e5⟩ := out (m := m) c [] e4
      rw [List.append_nil] at r4
      exact ⟨V3, (((r.trans (r1 C')).trans r2).trans r3).trans r4, e5⟩
    · obtain rfl : A = [] := h.1 q
      obtain ⟨C'', S', Z', r1, c', eS, _⟩ := pl (m := m) eY rfl c (.inr rfl)
      obtain ⟨A', B', rfl, hb⟩ := ex_bd m (i + 1) C''
      obtain ⟨X, r2, e2⟩ := lifted (m := m) (i := i) eS (fun f hf => (Nat.le_succ i).trans (hb.1 f hf)) k (A' ++ B')
      obtain ⟨V, r3, e3⟩ := out (m := m) c' [] (.of _ e2)
      rw [List.append_nil] at r3
      exact ⟨V, ((((r.trans r1).trans (erase' (ex_bd m) _ _ _ _)).tail (.go A' B' S' i (k + 2) hb)).trans r2).trans r3, e3⟩
end way

/-! ## The ranks -/
section ranks
variable {m : ℕ → ℕ∞}
/-- **Two points of reach are enough, for all kinds.** `I` is the set of kinds without a bound, the others stop at the parent; for `m`
the kinds in `I` have a bound of at least 2, and nothing is asked of the others. -/
theorem rank_le {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) {w w'} (e : E (some 0) w w') (h : Acc (Dn (Bd m)) w') :
    ∃ a : Acc (Dn (Max I)) w, a.rank ≤ h.rank := by
  refine RoadFootTwoEnough.le_of_sim (E (some 0)) (fun w v w' s e => ?_) e h
  obtain ⟨V, r, e'⟩ := sim hI s e
  exact ⟨V, TransGen.tail' r (.top V), e'⟩
/-- The word 0 N with N = n + 2: a leaf of kind n + 1 on a point of kind 0. -/
def start (n : ℕ) : F := pt nil 0 (pt nil (n + 1) nil)
theorem start_step {I n w v} (h : Step (Max I) w v) (e : w = start n) : ∃ k, v = pt nil 0 (it nil n [] k) := by
  cases h with
  | top => cases e
  | zero P j B S k => have := congrArg lk e; rw [lk_plug] at this; simp [lk, start] at this
  | go A B S i k h =>
    have h1 := congrArg lk e
    rw [lk_plug] at h1
    obtain rfl : i = n := by simpa [lk, start] using h1
    have h2 := congrArg dl e
    rw [dl_plug] at h2
    have h3 : (A ++ B).length = 1 := by simpa [dl, start] using h2
    obtain ⟨⟨P, j⟩, hf⟩ := List.length_eq_one_iff.1 h3
    rw [hf] at e
    simp only [plug, start, F.pt.injEq] at e
    obtain ⟨rfl, rfl, rfl, _⟩ := e
    cases A with
    | nil => rw [List.nil_append] at hf; subst hf; exact ⟨k, rfl⟩
    | cons f A =>
      simp only [List.cons_append, List.cons.injEq] at hf
      obtain ⟨rfl, _⟩ := hf
      by_cases q : i + 1 ∈ I
      · have := (h.2 q).1 (nil, 0) (by simp); simp at this
      · exact absurd (h.1 q) (by simp)
/-- From below, for arbitrary bounds on the kinds outside `I`. -/
theorem start_ge {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) (n) (b : Acc (Dn (Bd m)) (start n)) :
    ∃ a : Acc (Dn (Max I)) (start n), a.rank ≤ b.rank := by
  refine le_of_lt (fun v s b => ?_) b
  obtain ⟨k, rfl⟩ := start_step s rfl
  obtain ⟨V, r, e⟩ := short (m := m) (S := nil) (S' := nil) (i := n) (q0 := 0) (.bot _) .nil (by simp) k [(nil, 0)] 0 (by simp)
  have b0 : Bd m (n + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have t : TransGen (Step (Bd m)) (start n) (pt (pt nil 0 V) 0 V) :=
    TransGen.trans_left (.single (.go [] [(nil, 0)] nil n (k + 2) b0)) (r.trans ((dup nil 0 [] V).tail (.top _)))
  obtain ⟨c, l⟩ := rank_trans b t
  obtain ⟨d, l'⟩ := rank_le hI (w := pt nil 0 (it nil n [] k)) (.of _ (.pt V (.bot _) e)) c
  exact ⟨d, l'.trans_lt l⟩
/-- **A bound from 2 on is as good as none.** If each kind has a bound that is 0 or at least 2, then each word 0 N has the same rank as
in the system in which the kinds with bound 0 stop at the parent and all others go down to the first point of smaller kind. -/
theorem start_rank (h : ∀ i, m i = 0 ∨ 2 ≤ m i) (n) (a : Acc (Dn (Max {i | m i ≠ 0})) (start n)) (b : Acc (Dn (Bd m)) (start n)) :
    b.rank = a.rank :=
  le_antisymm (rank_reach (bd_free fun i hi => by simpa using hi) a).2 (start_ge (fun i hi => (h i).resolve_left hi) n b).2
theorem image (X) : ∃ X', E none X X' := by
  induction X with
  | nil => exact ⟨nil, .bot _⟩
  | pt S k Z i j =>
    obtain ⟨S', h⟩ := i
    obtain ⟨Z', h'⟩ := j
    exact ⟨_, .pt nil h (.of _ h')⟩
open RoadFootReachEnds
/-- `start_rank` without a hypothesis on termination. -/
theorem start_rank' (h : ∀ i, m i = 0 ∨ 2 ≤ m i) (n) :
    (ends_bd m (start n)).rank = (ends_free (fun _ _ _ q => (max_free q).imp id fun a => ⟨trivial, a.2⟩) (start n) :
      Acc (Dn (Max {i | m i ≠ 0})) (start n)).rank := start_rank h n _ _
/-- Bounds 0 on the same kinds, all other bounds at least 2: the same rank. -/
theorem start_same {m' : ℕ → ℕ∞} (h : ∀ i, m i = 0 ∨ 2 ≤ m i) (h' : ∀ i, m' i = 0 ∨ 2 ≤ m' i) (e : ∀ i, m i = 0 ↔ m' i = 0) (n) :
    (ends_bd m (start n)).rank = (ends_bd m' (start n)).rank := by
  have : {i | m i ≠ 0} = {i | m' i ≠ 0} := by ext i; exact not_congr (e i)
  rw [start_rank' h, start_rank' h']; simp only [this]
/-- Less reach, no greater rank, for the words 0 N; `m` is arbitrary. -/
theorem start_less {m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) (h' : ∀ i, m' i = 0 ∨ 2 ≤ m' i) (n) :
    (ends_bd m (start n)).rank ≤ (ends_bd m' (start n)).rank := by
  rw [start_rank' h']
  exact (rank_reach (bd_free fun i hi => by
    have := h i; rw [show m' i = 0 by simpa using hi] at this; exact le_antisymm this zero_le) _).2
/-- From below, for arbitrary bounds on the other kinds: if the `K` kinds in `s` have a bound of at least 2, then each word of the
unlimited system with kinds at most `K` has at most the rank of some word. -/
theorem count_ge (s : Finset ℕ) (h0 : 0 ∉ s) (h1 : ∀ i ∈ s, 2 ≤ m i) (b) (hb : RoadFootReachCount.Kd s.card b) :
    ∃ w, (ends b).rank ≤ (ends_bd m w).rank := by
  classical
  let t : ℕ → ℕ∞ := fun i => if i ∈ s then ⊤ else 0
  have e : Bd t = RoadFootReachMono.Max (s : Set ℕ) := by
    ext i A B
    exact bd_max (fun i q => if_neg q) (fun i q => if_pos q) i A B
  obtain ⟨w, hw⟩ := (RoadFootReachCount.count s h0 t (fun i hi => by simp [t, hi])).1 b hb
  obtain ⟨w', hw'⟩ := image w
  have H := rank_le (I := (s : Set ℕ)) h1 (.of 0 hw') (ends_bd m w')
  rw [← e] at H
  obtain ⟨x, l⟩ := H
  obtain ⟨y, l'⟩ := hw x
  exact ⟨w', l'.trans l⟩
/-- **Only the number of kinds with a bound of at least 2 counts**, if the others stop at the parent. The ranks lie between those of
the unlimited system with kinds at most `s.card` and with kinds at most `s.card + 1`. -/
theorem count_two (s : Finset ℕ) (h0 : 0 ∉ s) (h1 : ∀ i ∈ s, 2 ≤ m i) (h2 : ∀ i ∉ s, m i = 0) :
    (∀ b, RoadFootReachCount.Kd s.card b → ∃ w, (ends b).rank ≤ (ends_bd m w).rank) ∧
    ∃ c : F → F, ∀ w, RoadFootReachCount.Kd (s.card + 1) (c w) ∧ (ends_bd m w).rank ≤ (ends (c w)).rank := by
  classical
  let t : ℕ → ℕ∞ := fun i => if i ∈ s then ⊤ else 0
  obtain ⟨a, b⟩ := RoadFootReachCount.count s h0 t (fun i hi => by simp [t, hi])
  obtain ⟨c, hc⟩ := b fun i hi => by simp [t, hi]
  have e : Bd t = RoadFootReachMono.Max (s : Set ℕ) := by
    ext i A B
    exact bd_max (fun i q => if_neg q) (fun i q => if_pos q) i A B
  constructor
  · intro b hb
    obtain ⟨w, hw⟩ := a b hb
    obtain ⟨w', hw'⟩ := image w
    have H := rank_le (I := (s : Set ℕ)) h1 (.of 0 hw') (ends_bd m w')
    rw [← e] at H
    obtain ⟨x, l⟩ := H
    obtain ⟨y, l'⟩ := hw x
    exact ⟨w', l'.trans l⟩
  · refine ⟨c, fun w => ⟨(hc w).1, ?_⟩⟩
    obtain ⟨x, l⟩ := (hc w).2 (ends (c w))
    refine le_trans ?_ l
    refine less_reach_all (m' := t) (fun i => ?_) (fun i => ?_) w
    · by_cases hi : i ∈ s <;> simp [t, hi, h2]
    · by_cases hi : i ∈ s <;> simp [t, hi]
end ranks
end LogicUnity.CrossRepo.RoadFootTwoAll
