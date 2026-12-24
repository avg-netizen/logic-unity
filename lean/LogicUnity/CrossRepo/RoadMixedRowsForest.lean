import LogicUnity.CrossRepo.RoadMixedRowsDef

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 2: labelled ordered forests

`Frt`: ordered forests with labels (first child, next sibling). `Inc s F G`: F goes into G, order, labels and "below" are kept in both directions, and a node with a direct label goes to a child of the
image of its parent; s says whether the roots of G are the children of the image of the parent of the roots of F.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows

inductive Frt | nil | cons (l : Lab) (k r : Frt) deriving DecidableEq, Repr
namespace Frt
def app : Frt → Frt → Frt | nil, G => G | cons l k r, G => cons l k (r.app G)
instance : Append Frt := ⟨app⟩
@[simp] theorem nil_app (G : Frt) : nil ++ G = G := rfl
@[simp] theorem cons_app (l : Lab) (k r G : Frt) : cons l k r ++ G = cons l k (r ++ G) := rfl
@[simp] theorem app_nil : ∀ F : Frt, F ++ nil = F | nil => rfl | cons l k r => by rw [cons_app, app_nil r]
@[simp] theorem app_assoc : ∀ F G H : Frt, F ++ G ++ H = F ++ (G ++ H) | nil, _, _ => rfl | cons l k r, G, H => by simp only [cons_app, app_assoc r]
theorem split : ∀ {X Y F G : Frt}, X ++ Y = F ++ G → (∃ M, X = F ++ M ∧ G = M ++ Y) ∨ ∃ M, F = X ++ M ∧ Y = M ++ G
  | nil, Y, F, G, h => .inr ⟨F, rfl, h⟩
  | cons l k r, Y, nil, G, h => .inl ⟨cons l k r, rfl, h.symm⟩
  | cons l k r, Y, cons l' k' r', G, h => by
    simp only [cons_app, cons.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rcases split h with ⟨M, rfl, e⟩ | ⟨M, rfl, e⟩
    · exact .inl ⟨M, rfl, e⟩
    · exact .inr ⟨M, rfl, e⟩
/-- The label x occurs. -/
def Has (x : Lab) : Frt → Prop | nil => False | cons l k r => l = x ∨ Has x k ∨ Has x r
@[simp] theorem has_app (x : Lab) : ∀ F G : Frt, Has x (F ++ G) ↔ Has x F ∨ Has x G
  | nil, G => by simp [Has]
  | cons l k r, G => by simp only [cons_app, Has, has_app x r G, or_assoc]
/-- The number of roots with the label x. -/
def top (x : Lab) : Frt → ℕ | nil => 0 | cons l _ r => (if l = x then 1 else 0) + top x r
@[simp] theorem top_app (x : Lab) : ∀ F G : Frt, top x (F ++ G) = top x F + top x G
  | nil, G => by simp [top]
  | cons l k r, G => by simp only [cons_app, top, top_app x r G, Nat.add_assoc]
end Frt
open Frt

inductive Inc : Bool → Frt → Frt → Prop
  | nil (s : Bool) (G : Frt) : Inc s .nil G
  | mat {s : Bool} {l : Lab} {k r k' r' : Frt} : (l.dir = true → s = true) → Inc true k k' → Inc s r r' → Inc s (.cons l k r) (.cons l k' r')
  | down {s : Bool} {l : Lab} {X Y Z k r : Frt} : Z = X ++ Y → Inc false X k → Inc s Y r → Inc s Z (.cons l k r)

namespace Inc
theorem skip {s : Bool} {l : Lab} {F k r : Frt} (h : Inc s F r) : Inc s F (.cons l k r) := .down (X := .nil) rfl (.nil _ _) h
theorem under {s : Bool} {l : Lab} {F k r : Frt} (h : Inc false F k) : Inc s F (.cons l k r) := .down (app_nil F).symm h (.nil _ _)
theorem weak {F G : Frt} {s : Bool} (h : Inc s F G) : Inc true F G := by
  induction h with
  | nil => exact .nil _ _
  | mat _ h _ _ i => exact .mat (fun _ => rfl) h i
  | down e h _ _ i => exact .down e h i
theorem left {s : Bool} {F G : Frt} (h : Inc s F G) : ∀ H : Frt, Inc s F (H ++ G) | .nil => h | .cons _ _ r => skip (left h r)
theorem app {s : Bool} {F G F' G' : Frt} (h : Inc s F G) (h' : Inc s F' G') : Inc s (F ++ F') (G ++ G') := by
  induction h with
  | nil s G => exact h'.left G
  | mat a h _ _ i => exact .mat a h (i h')
  | down e h _ _ i => exact .down (by rw [e, app_assoc]) h (i h')
theorem right {s : Bool} {F G : Frt} (h : Inc s F G) (H : Frt) : Inc s F (G ++ H) := by simpa using h.app (.nil s H)
theorem refl : ∀ F : Frt, Inc true F F | .nil => .nil _ _ | .cons _ k r => .mat (fun _ => rfl) (refl k) (refl r)
theorem parts {s : Bool} {Z G : Frt} (h : Inc s Z G) : ∀ F F' : Frt, Z = F ++ F' → Inc s F G ∧ Inc s F' G := by
  induction h with
  | nil s G => intro F F' e; cases F <;> cases F' <;> first | exact ⟨.nil _ _, .nil _ _⟩ | cases e
  | @mat s l k r k' r' a h h' _ i =>
    intro F F' e
    cases F with
    | nil => subst e; exact ⟨.nil _ _, .mat a h h'⟩
    | cons l₁ k₁ r₁ =>
      simp only [cons_app, Frt.cons.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      exact ⟨.mat a h (i _ _ e).1, skip (i _ _ e).2⟩
  | down e h h' i i' =>
    intro F F' e'
    rcases split (e.symm.trans e') with ⟨M, a, b⟩ | ⟨M, a, b⟩
    · exact ⟨under (i _ _ a).1, .down b (i _ _ a).2 h'⟩
    · exact ⟨.down a h (i' _ _ b).1, skip (i' _ _ b).2⟩
theorem fst {s : Bool} {F F' G : Frt} (h : Inc s (F ++ F') G) : Inc s F G := (h.parts _ _ rfl).1
theorem snd {s : Bool} {F F' G : Frt} (h : Inc s (F ++ F') G) : Inc s F' G := (h.parts _ _ rfl).2
theorem has {s : Bool} {F G : Frt} (h : Inc s F G) {x : Lab} : Has x F → Has x G := by
  induction h with
  | nil => exact False.elim
  | mat _ _ _ i i' => exact Or.imp id (Or.imp i i')
  | down e _ _ i i' => subst e; rw [has_app]; exact fun a => .inr (a.imp i i')
theorem top_le {s : Bool} {F G : Frt} (h : Inc s F G) {x : Lab} (d : x.dir = true) : top x F ≤ top x G ∧ (s = false → top x F = 0) := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | @mat s l k r k' r' a _ _ _ i =>
    refine ⟨by simp only [top]; have := i.1; omega, fun e => ?_⟩
    have : l ≠ x := by rintro rfl; have := a d; simp_all
    simp [top, this, i.2 e]
  | down e _ _ i i' =>
    subst e
    have := i.2 rfl
    refine ⟨by simp only [top, top_app]; have := i'.1; omega, fun e => ?_⟩
    simp [this, i'.2 e]
theorem not_nil {s : Bool} {l : Lab} {k r : Frt} : ¬ Inc s (.cons l k r) .nil := nofun
/-- One tree. -/
theorem one {s : Bool} {l l' : Lab} {k k' r' : Frt} (h : Inc s (.cons l k .nil) (.cons l' k' r')) :
    (l = l' ∧ Inc true k k') ∨ Inc false (.cons l k .nil) k' ∨ Inc s (.cons l k .nil) r' := by
  cases h with
  | mat _ h _ => exact .inl ⟨rfl, h⟩
  | @down _ _ X Y _ _ _ e h h' =>
    cases X with
    | nil => rw [nil_app] at e; subst e; exact .inr (.inr h')
    | cons l₁ k₁ r₁ =>
      simp only [cons_app, Frt.cons.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      cases r₁ with
      | nil => exact .inr (.inl h)
      | cons => cases e
theorem one_app {s : Bool} {l : Lab} {k : Frt} : ∀ {G H : Frt}, Inc s (.cons l k .nil) (G ++ H) → Inc s (.cons l k .nil) G ∨ Inc s (.cons l k .nil) H
  | .nil, _, h => .inr h
  | .cons l' k' r', H, h => by
    cases h with
    | mat a h _ => exact .inl (.mat a h (.nil _ _))
    | @down _ _ X Y _ _ _ e h h' =>
      cases X with
      | nil => rw [nil_app] at e; subst e; exact (one_app h').imp skip id
      | cons l₁ k₁ r₁ =>
        simp only [cons_app, Frt.cons.injEq] at e
        obtain ⟨rfl, rfl, e⟩ := e
        cases r₁ with
        | nil => exact .inl (under h)
        | cons => cases e
theorem lower {x : Lab} {C : Frt} (d : x.dir = false) : ∀ {G : Frt} {s : Bool}, Inc s (.cons x C .nil) G → Inc false (.cons x C .nil) G
  | .nil, _, h => (not_nil h).elim
  | .cons l' k' r', _, h => by
    rcases one h with ⟨rfl, i⟩ | i | i
    · exact .mat (by simp [d]) i (.nil _ _)
    · exact under i
    · exact skip (lower d i)
/-- A child that is not direct goes in, if its parent does. -/
theorem child {l x : Lab} {F C F' : Frt} (d : x.dir = false) : ∀ {G : Frt} {s : Bool}, Inc s (.cons l (F ++ .cons x C F') .nil) G → Inc false (.cons x C .nil) G
  | .nil, _, h => (not_nil h).elim
  | .cons l' k' r', _, h => by
    rcases one h with ⟨_, h⟩ | h | h
    · exact under (lower d (Inc.fst (F := .cons x C .nil) (F' := F') h.snd))
    · exact under (child d h)
    · exact skip (child d h)
/-- A direct root cuts the forest. -/
theorem cut {x : Lab} {C : Frt} (d : x.dir = true) : ∀ {G F F' : Frt} {s : Bool}, Inc s (F ++ .cons x C F') G →
    ∃ G₁ C' G₂, G = G₁ ++ .cons x C' G₂ ∧ Inc s F G₁ ∧ Inc true C C' ∧ Inc s F' G₂ ∧ s = true
  | .nil, F, F', _, h => by cases F <;> exact (not_nil h).elim
  | .cons l' k' r', F, F', s, h => by
    generalize e₀ : F ++ .cons x C F' = Z at h
    cases h with
    | nil => cases F <;> cases e₀
    | mat a h h' =>
      cases F with
      | nil =>
        simp only [nil_app, Frt.cons.injEq] at e₀
        obtain ⟨rfl, rfl, rfl⟩ := e₀
        exact ⟨.nil, _, _, rfl, .nil _ _, h, h', a d⟩
      | cons =>
        simp only [cons_app, Frt.cons.injEq] at e₀
        obtain ⟨rfl, rfl, rfl⟩ := e₀
        obtain ⟨G₁, C', G₂, rfl, i, j, k, e⟩ := cut d h'
        exact ⟨.cons _ k' G₁, C', G₂, rfl, .mat a h i, j, k, e⟩
    | @down _ _ X Y _ _ _ e h h' =>
      rcases split (e.symm.trans e₀.symm) with ⟨M, a, b⟩ | ⟨M, a, b⟩
      · cases M with
        | nil =>
          rw [nil_app] at b; subst b
          obtain ⟨G₁, C', G₂, rfl, _, j, k, e⟩ := cut (F := .nil) d h'
          rw [app_nil] at a; subst a
          exact ⟨.cons _ k' G₁, C', G₂, rfl, under h, j, k, e⟩
        | cons =>
          simp only [cons_app, Frt.cons.injEq] at b
          obtain ⟨rfl, rfl, rfl⟩ := b
          subst a
          obtain ⟨_, _, _, _, _, _, _, e⟩ := cut d h
          cases e
      · subst a; subst b
        obtain ⟨G₁, C', G₂, rfl, i, j, k, e⟩ := cut d h'
        exact ⟨.cons _ k' G₁, C', G₂, rfl, .down rfl h i, j, k, e⟩
/-- The row n with the content of a kid, in a block. -/
theorem head {C C' L L' : Frt} (c : Has .a C) (hL : ¬ Has .a L') : ∀ {P' F : Frt} {s : Bool}, ¬ Has .a P' → Inc s (F ++ .cons .n C L) (P' ++ .cons .n C' L') →
    (Inc true C C' ∧ Inc s L L') ∨ Inc false (.cons .n C .nil) C'
  | .nil, F, s, _, h => by
    generalize e₀ : F ++ .cons .n C L = Z at h
    cases h with
    | nil => cases F <;> cases e₀
    | mat _ h h' =>
      cases F with
      | nil => cases e₀; exact .inl ⟨h, h'⟩
      | cons =>
        simp only [cons_app, Frt.cons.injEq] at e₀
        obtain ⟨rfl, rfl, rfl⟩ := e₀
        exact (hL (h'.has (by simp [Has, c]))).elim
    | @down _ _ X Y _ _ _ e h h' =>
      rcases split (e.symm.trans e₀.symm) with ⟨M, a, b⟩ | ⟨M, a, b⟩
      · cases M with
        | nil => rw [nil_app] at b; subst b; exact (hL (h'.has (by simp [Has, c]))).elim
        | cons =>
          simp only [cons_app, Frt.cons.injEq] at b
          obtain ⟨rfl, rfl, rfl⟩ := b
          subst a
          exact .inr (lower rfl (Inc.fst (F := .cons .n C .nil) h.snd))
      · subst b; exact (hL (h'.has (by simp [Has, c]))).elim
  | .cons l k P', F, s, hP, h => by
    simp only [Has, not_or] at hP
    generalize e₀ : F ++ .cons .n C L = Z at h
    cases h with
    | nil => cases F <;> cases e₀
    | mat _ h h' =>
      cases F with
      | nil => cases e₀; exact (hP.2.1 (h.has c)).elim
      | cons =>
        simp only [cons_app, Frt.cons.injEq] at e₀
        obtain ⟨rfl, rfl, rfl⟩ := e₀
        exact head c hL hP.2.2 h'
    | @down _ _ X Y _ _ _ e h h' =>
      rcases split (e.symm.trans e₀.symm) with ⟨M, a, b⟩ | ⟨M, a, b⟩
      · cases M with
        | nil => rw [nil_app] at b; subst b; exact head (F := .nil) c hL hP.2.2 h'
        | cons =>
          simp only [cons_app, Frt.cons.injEq] at b
          obtain ⟨rfl, rfl, rfl⟩ := b
          subst a
          exact (hP.2.1 (h.has (by simp [Has, c]))).elim
      · subst b; exact head c hL hP.2.2 h'
end Inc
theorem cut_eq {x : Lab} {C D : Frt} : ∀ {G A G' B : Frt}, top x A = 0 → top x B = 0 → G ++ .cons x C G' = A ++ .cons x D B → G = A ∧ C = D ∧ G' = B
  | .nil, .nil, _, _, _, _, e => by cases e; exact ⟨rfl, rfl, rfl⟩
  | .nil, .cons l k r, _, _, h, _, e => by cases e; simp [top] at h
  | .cons l k r, .nil, _, _, _, h, e => by
    simp only [cons_app, nil_app, Frt.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    simp [top] at h
  | .cons l k r, .cons l' k' r', _, _, h, h', e => by
    simp only [cons_app, Frt.cons.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain ⟨rfl, a⟩ := cut_eq (by simp only [top] at h; omega) h' e
    exact ⟨rfl, a⟩

end LogicUnity.CrossRepo.MixedRows
