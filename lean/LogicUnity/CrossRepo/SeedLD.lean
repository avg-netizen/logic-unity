import LogicUnity.CrossRepo.SeedActions

/-!
Application and composition on critical indices. The concrete table uses
residue labels with zero for the last entry. The greatest index represents
overflow, so order is strict only while there is still room.
-/

namespace LogicUnity.CrossRepo.Seed

/-- A quotient of left translations by critical index. Representatives
let us evaluate the action without searching the fibre. -/
structure CriticalAction (A X : Type) where
  app : A → A → A
  comp : A → A → A
  crit : A → X
  rep : X → A
  section_eq : ∀ x, crit (rep x) = x
  descent : ∀ a b, crit (app a b) = crit (app a (rep (crit b)))
  compose : ∀ a b c, app (comp a b) c = app a (app b c)
  exchange : ∀ a b, comp (app a b) a = comp a b

namespace CriticalAction
variable {A X : Type} (T : CriticalAction A X)

def act (a : A) (x : X) := T.crit (T.app a (T.rep x))

theorem unique (f : A → X → X) (h : ∀ a b, T.crit (T.app a b) = f a (T.crit b)) :
    f = T.act := by
  funext a x
  unfold act
  rw [h, T.section_eq]

theorem ld (a b c : A) : T.app a (T.app b c) = T.app (T.app a b) (T.app a c) := by
  rw [← T.compose, ← T.exchange a b, T.compose]

theorem act_comp (a b : A) (x : X) :
    T.act (T.comp a b) x = T.act a (T.act b x) := by
  unfold act
  rw [T.compose, T.descent a]

theorem intertwine (a b : A) (x : X) :
    T.act (T.app a b) (T.act a x) = T.act a (T.act b x) := by
  rw [← T.act_comp, T.exchange, T.act_comp]

end CriticalAction

namespace A4

/-- Hex digit b, counting from the right, stores the entry in column b.
The successor column and LD are checked below. -/
def row (a : Fin 16) : ℕ :=
  match a.val with
  | 0 => 0xfedcba9876543210
  | 1 => 0xec20ec20ec20ec20
  | 2 => 0xfc30fc30fc30fc30
  | 3 => 0xc840c840c840c840
  | 4 => 0xfed87650fed87650
  | 5 => 0xe860e860e860e860
  | 6 => 0xf870f870f870f870
  | 7 => 0x8080808080808080
  | 8 => 0xfedcba90fedcba90
  | 9 => 0xeca0eca0eca0eca0
  | 10 => 0xfcb0fcb0fcb0fcb0
  | 11 => 0xc0c0c0c0c0c0c0c0
  | 12 => 0xfed0fed0fed0fed0
  | 13 => 0xe0e0e0e0e0e0e0e0
  | 14 => 0xf0f0f0f0f0f0f0f0
  | _ => 0x0000000000000000

def app (a b : Fin 16) : Fin 16 :=
  ⟨(row a >>> (4 * b.val)) % 16, Nat.mod_lt _ (by decide)⟩

def comp (a b : Fin 16) : Fin 16 := app a (b + 1) - 1

def crit (a : Fin 16) : Fin 5 :=
  if a.val % 2 ≠ 0 then 0 else if a.val % 4 ≠ 0 then 1 else
  if a.val % 8 ≠ 0 then 2 else if a.val ≠ 0 then 3 else 4

def rep (x : Fin 5) : Fin 16 := ⟨2^x.val % 16, Nat.mod_lt _ (by decide)⟩

def act (a : Fin 16) (x : Fin 5) := crit (app a (rep x))

theorem successor : ∀ a, app a 1 = a + 1 := by decide +kernel

theorem braid : ∀ a b, comp (app a b) a = comp a b := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem composition : ∀ a b c, app (comp a b) c = app a (app b c) := by decide +kernel

theorem critical : ∀ a b, crit (app a b) = act a (crit b) := by decide +kernel

theorem order : ∀ a x y, x < y → act a x < act a y ∨ act a x = 4 := by decide +kernel

def model : CriticalAction (Fin 16) (Fin 5) where
  app := app
  comp := comp
  crit := crit
  rep := rep
  section_eq := by decide +kernel
  descent := critical
  compose := composition
  exchange := braid

theorem ld (a b c : Fin 16) : app a (app b c) = app (app a b) (app a c) :=
  model.ld a b c

theorem assoc (a b c : Fin 16) : comp (comp a b) c = comp a (comp b c) := by
  have inj : ∀ x y, app x 1 = app y 1 → x = y := by decide +kernel
  apply inj
  simp only [composition]

set_option maxHeartbeats 1500000 in
theorem app_comp : ∀ a b c, app a (comp b c) = comp (app a b) (app a c) := by
  decide +kernel

theorem identity : ∀ a, comp a 0 = a ∧ comp 0 a = a ∧ app 0 a = a ∧ app a 0 = 0 := by
  decide +kernel

theorem crit_comp : ∀ a b, crit (comp a b) = min (crit a) (crit b) := by decide +kernel

theorem first_moved : ∀ a x, x < 4 →
    (x < crit a → act a x = x) ∧ (crit a ≤ x → x < act a x) := by decide +kernel

theorem monotone (a : Fin 16) : Monotone (act a) := by
  have h : ∀ a x y, x ≤ y → act a x ≤ act a y := by decide +kernel
  exact fun _ _ => h a _ _

theorem act_comp (a b : Fin 16) (x : Fin 5) :
    act (comp a b) x = act a (act b x) :=
  model.act_comp a b x

theorem intertwine (a b : Fin 16) (x : Fin 5) :
    act (app a b) (act a x) = act a (act b x) :=
  model.intertwine a b x

/-- On a seed sample the only loss of order is the collapse of
two distinct indices at overflow. -/
theorem game_zero_iff {ι : Type} (a : Fin 16) (v : ι → Fin 5) :
    BackAndForth 0 (fun i => (v i).val) (fun i => (act a (v i)).val) ↔
    ∀ i j, act a (v i) = 4 → act a (v j) = 4 → v i = v j := by
  change (∀ i j, v i ≤ v j ↔ act a (v i) ≤ act a (v j)) ↔ _
  constructor
  · intro h i j hi hj
    exact le_antisymm ((h i j).mpr (hi.trans hj.symm).le) ((h j i).mpr (hj.trans hi.symm).le)
  · intro h i j
    refine ⟨fun le => monotone a le, fun le => ?_⟩
    by_contra! gt
    rcases order a _ _ gt with lt | eq
    · exact (not_lt.mpr le) lt
    · have hi : act a (v i) = 4 := by
        have := monotone a gt.le
        omega
      exact gt.ne (h j i eq hi)

/-- The unit-shift counterexample at (1,0,0) is repaired by changing
which row with critical index zero acts on zero. All outputs here are live. -/
theorem repair :
    crit 2 = 1 ∧ crit 1 = 0 ∧ act 1 0 = 1 ∧ act 2 0 = 0 ∧
    crit (app 2 1) = 0 ∧ act (app 2 1) 0 = 2 ∧ act 2 (act 1 0) = 2 := by
  decide +kernel

/-- Two applications to the generator suffice to recover every row
from its action and the two subsequent actions. -/
theorem two_steps : ∀ a b, (∀ x, act a x = act b x) →
    (∀ x, act (app a 1) x = act (app b 1) x) →
    (∀ x, act (app (app a 1) 1) x = act (app (app b 1) 1) x) → a = b := by
  decide +kernel

theorem one_step_fails :
    (∀ x, act 1 x = act 9 x) ∧ (∀ x, act (app 1 1) x = act (app 9 1) x) ∧
    act (app (app 1 1) 1) 1 ≠ act (app (app 9 1) 1) 1 := by decide +kernel

/-- Any coding that recovers the critical action and supports even
right-application to the generator needs a distinct code for each row. -/
theorem code_injective {C : Type} (code : Fin 16 → C) (read : C → Fin 5 → Fin 5)
    (step : C → C) (observe : ∀ a, read (code a) = act a)
    (next : ∀ a, step (code a) = code (app a 1)) : Function.Injective code := by
  intro a b e
  apply two_steps
  · rw [← observe, ← observe b, e]
    exact fun _ => rfl
  · rw [← observe, ← observe (app b 1), ← next, ← next b, e]
    exact fun _ => rfl
  · simp only [← observe, ← next, e, implies_true]

theorem no_action_application :
    ¬ ∃ op : (Fin 5 → Fin 5) → (Fin 5 → Fin 5) → (Fin 5 → Fin 5),
      ∀ a b, op (act a) (act b) = act (app a b) := by
  rintro ⟨op,h⟩
  have inj := code_injective act id (fun f => op f (act 1)) (fun _ => rfl) (fun a => h a 1)
  exact (by decide : (1 : Fin 16) ≠ 9) (inj (funext one_step_fails.1))

end A4
end LogicUnity.CrossRepo.Seed
