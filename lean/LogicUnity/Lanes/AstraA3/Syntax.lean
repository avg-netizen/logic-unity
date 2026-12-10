import LogicUnity.Lanes.AstraA2.Operators
import LogicUnity.Lanes.AstraA2.Four

namespace LogicUnity.Lanes.AstraA3
open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- Five syntactic positions. Only items under an ordinary nonroot node admit units. -/
inductive Zone
  | roots | kids | items | forest | body
  deriving DecidableEq, Repr

def Zone.under : Zone → Zone
  | .roots => .kids
  | _ => .items

/-- A K in a marker body reads the owner of the immediately enclosing unit. -/
inductive Term : Zone → Type
  | nil {z} : Term z
  | node {z} (i : Term z) (k : Term z.under) : Term z
  | unit (i : Term .items) (l : Term .forest) : Term .items
  | mark (l : Term .forest) (b : Term .body) : Term .forest
  | copy (b : Term .body) : Term .body
  deriving Repr

abbrev Items := Term .items
abbrev Roots := Term .roots
abbrev Forest := Term .forest
abbrev Body := Term .body

namespace Term

def width : Term z → ℕ
  | .nil => 0
  | .node i k => i.width + 1 + k.width
  | .unit i l => i.width + 1 + l.width
  | .mark l b => l.width + 1 + b.width
  | .copy b => b.width + 1

/-- Only the active rightmost chain matters. The parameter is the transient count
of the captured owner, supplied by the enclosing unit. -/
def delay (t : Term z) (owner : ℕ) : ℕ :=
  match t with
  | .nil => 0
  | .node _ k => k.delay 0
  | .unit i l => match l with
    | .nil => i.delay 0 + 1
    | _ => l.delay (i.delay 0)
  | .mark _ b => match b with
    | .nil => owner + 1
    | _ => b.delay owner
  | .copy _ => owner + 1

def rep (h : Term z → Term z) (n : ℕ) (i : Term z) := h^[n] i

theorem rep_zero (h : Term z → Term z) (i : Term z) : rep h 0 i = i := rfl
theorem rep_succ (h : Term z → Term z) (n : ℕ) (i : Term z) :
    rep h (n+1) i = h (rep h n i) := Function.iterate_succ_apply' ..

/-- M never acts inside an earlier sibling. The owner term is carried only through
the forest and body frames. -/
inductive Move : {z : Zone} → Items → Term z → Term z → Prop
  | node {s : Items} {i : Term z} {k k' : Term z.under} :
      Move .nil k k' → Move s (.node i k) (.node i k')
  | unit {s i : Items} {l l' : Forest} : Move i l l' → Move s (.unit i l) (.unit i l')
  | mark {s : Items} {l : Forest} {b b' : Body} : Move s b b' → Move s (.mark l b) (.mark l b')
  | unit0 {s i : Items} : Move s (.unit i .nil) (.node i i)
  | mark0 {s : Items} {l : Forest} : Move s (.mark l .nil) (.node l s)
  | copy {s : Items} {b : Body} : Move s (.copy b) (.node b s)

inductive Lim : {z : Zone} → Term z → (ℕ → Term z) → Prop
  | node {i : Term z} {k : Term z.under} {f} :
      Lim k f → Lim (.node i k) (fun m => .node i (f m))
  | unit {i : Items} {l : Forest} {f} : Lim l f → Lim (.unit i l) (fun m => .unit i (f m))
  | mark {l : Forest} {b : Body} {f} : Lim b f → Lim (.mark l b) (fun m => .mark l (f m))
  | nodeLeaf (i : Term z) (k : Term z.under) :
      Lim (.node i (.node k .nil)) (fun m => rep (fun j => .node j k) (2^m) i)
  | unitLeaf (i : Items) (l : Forest) :
      Lim (.unit i (.node l .nil)) (fun m => rep (fun j => .unit j l) (2^m) i)
  | markLeaf (l : Forest) (b : Body) :
      Lim (.mark l (.node b .nil)) (fun m => rep (fun j => .mark j b) (2^m) l)

theorem classify (s : Items) (t : Term z) :
    t = .nil ∨ (∃ i, t = .node i .nil) ∨ (∃ u, Move s t u) ∨ ∃ f, Lim t f := by
  induction t generalizing s with
  | nil => exact Or.inl rfl
  | node i k _ ih =>
    rcases ih (.nil : Items) with hk | ⟨k',hk⟩ | ⟨u,hu⟩ | ⟨f,hf⟩
    · subst k; exact Or.inr (.inl ⟨i,rfl⟩)
    · subst k; exact Or.inr (.inr (.inr ⟨_,.nodeLeaf _ _⟩))
    · exact Or.inr (.inr (.inl ⟨_,.node hu⟩))
    · exact Or.inr (.inr (.inr ⟨_,.node hf⟩))
  | unit i l _ ih =>
    rcases ih i with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst l; exact Or.inr (.inr (.inl ⟨_,.unit0⟩))
    · subst l; exact Or.inr (.inr (.inr ⟨_,.unitLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.unit h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.unit h⟩))
  | mark l b _ ih =>
    rcases ih s with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst b; exact Or.inr (.inr (.inl ⟨_,.mark0⟩))
    · subst b; exact Or.inr (.inr (.inr ⟨_,.markLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.mark h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.mark h⟩))
  | copy b _ => exact Or.inr (.inr (.inl ⟨_,.copy⟩))

theorem Move.nonempty {s : Items} {t u : Term z} (h : Move s t u) :
    t ≠ .nil ∧ u ≠ .nil := by cases h <;> exact ⟨by simp,by simp⟩

theorem delay_unit {i : Items} {l : Forest} (h : l ≠ .nil) (v : ℕ) :
    (unit i l).delay v = l.delay (i.delay 0) := by cases l <;> simp_all [delay]

theorem delay_mark {l : Forest} {b : Body} (h : b ≠ .nil) (v : ℕ) :
    (mark l b).delay v = b.delay v := by cases b <;> simp_all [delay]

theorem delay_items (i : Items) (v : ℕ) : i.delay v = i.delay 0 := by cases i <;> rfl

theorem Move.decreases {s : Items} {t u : Term z} (h : Move s t u) :
    u.delay (s.delay 0) + 1 = t.delay (s.delay 0) := by
  induction h with
  | node h ih => exact ih
  | unit h ih => rw [delay_unit h.nonempty.1,delay_unit h.nonempty.2]; exact ih
  | mark h ih => rw [delay_mark h.nonempty.1,delay_mark h.nonempty.2]; exact ih
  | unit0 | mark0 | copy => rfl

end Term
end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.Term.classify
#print axioms LogicUnity.Lanes.AstraA3.Term.Move.decreases
