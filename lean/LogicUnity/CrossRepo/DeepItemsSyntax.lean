import LogicUnity.Lanes.AstraA3.TwoMarkers

/-! The grammar of `ForeignItems` with nodes hung under a copy head (note A-R980).

`copy b k` is a copy head over the body `b` with the list of nodes `k` under the head.
`copy b nil` is the old copy head. Two rules are new: a last node without children
repeats the head block (`Lim.copyLeaf`), and moves and limits inside the list pass
through the head (`Move.deep`, `Lim.deep`). -/
namespace LogicUnity.CrossRepo.DeepItems
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA3 (Zone)

/-- A K in a marker body reads the owner of the immediately enclosing unit. -/
inductive Term : Zone → Type
  | nil {z} : Term z
  | node {z} (i : Term z) (k : Term z.under) : Term z
  | unit (i : Term .items) (l : Term .forest) : Term .items
  | mark (l : Term .forest) (b : Term .body) : Term .forest
  | copy (b : Term .body) (k : Term .kids) : Term .body
  /-- A relocatable literal foreign block with finite-depth dyadic children. -/
  | omega : Term .items
  /-- The same three rows placed after an Items list. -/
  | om (i : Term .items) : Term .items
  /-- The marker and short row of a pair, as a forest element: `unit i kf` has the rows
  of `om i`, and further markers may follow it in the forest. -/
  | kf : Term .forest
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
  | .copy b k => b.width + 1 + k.width
  | .omega => 3
  | .om i => i.width + 3
  | .kf => 2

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
  | .copy _ k => match k with
    | .nil => owner + 1
    | _ => k.delay 0
  | .omega => 0
  | .om i => i.delay 0 + 1
  | .kf => owner + 1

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
  | copy {s : Items} {b : Body} : Move s (.copy b .nil) (.node b s)
  | deep {s : Items} {b : Body} {k k' : Term .kids} :
      Move .nil k k' → Move s (.copy b k) (.copy b k')
  /-- Four M calls: the pair becomes a unit over the list, whose marker body is a copy
  head with one node under it, the children of the node being a copy of the list. -/
  | om {s i : Items} : Move s (.om i) (.unit i (.mark .nil (.copy .nil (.node .nil i))))
  /-- The same four M calls for the forest element, when it is the whole forest. -/
  | kf {s : Items} : Move s .kf (.mark .nil (.copy .nil (.node .nil s)))

/-- The finite grammar embeds without changing its interpretation or placement. -/
def ofOld : LogicUnity.Lanes.AstraA3.Term z → Term z
  | .nil => .nil
  | .node i k => .node (ofOld i) (ofOld k)
  | .unit i l => .unit (ofOld i) (ofOld l)
  | .mark l b => .mark (ofOld l) (ofOld b)
  | .copy b => .copy (ofOld b) .nil

@[simp] theorem ofOld_width (t : LogicUnity.Lanes.AstraA3.Term z) :
    (ofOld t).width = t.width := by
  induction t <;> simp_all [ofOld,width,LogicUnity.Lanes.AstraA3.Term.width]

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
  | deep {b : Body} {k : Term .kids} {f} :
      Lim k f → Lim (.copy b k) (fun m => .copy b (f m))
  | copyLeaf (b : Body) (k : Term .kids) :
      Lim (.copy b (.node k .nil)) (fun m => rep (fun x => .copy x k) (2^m) b)
  | omega :
      Lim .omega (fun m => ofOld (.unit .nil (.mark .nil (LogicUnity.Lanes.AstraA3.bare (2^m)))))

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
  | copy b k _ ih =>
    rcases ih (.nil : Items) with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst k; exact Or.inr (.inr (.inl ⟨_,.copy⟩))
    · subst k; exact Or.inr (.inr (.inr ⟨_,.copyLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.deep h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.deep h⟩))
  | omega => exact Or.inr (.inr (.inr ⟨_,.omega⟩))
  | om i _ => exact Or.inr (.inr (.inl ⟨_,.om⟩))
  | kf => exact Or.inr (.inr (.inl ⟨_,.kf⟩))

theorem Move.nonempty {s : Items} {t u : Term z} (h : Move s t u) :
    t ≠ .nil ∧ u ≠ .nil := by cases h <;> exact ⟨by simp,by simp⟩

theorem delay_unit {i : Items} {l : Forest} (h : l ≠ .nil) (v : ℕ) :
    (unit i l).delay v = l.delay (i.delay 0) := by cases l <;> simp_all [delay]

theorem delay_mark {l : Forest} {b : Body} (h : b ≠ .nil) (v : ℕ) :
    (mark l b).delay v = b.delay v := by cases b <;> simp_all [delay]

theorem delay_copy {b : Body} {k : Term .kids} (h : k ≠ .nil) (v : ℕ) :
    (copy b k).delay v = k.delay 0 := by cases k <;> simp_all [delay]

theorem delay_items (i : Items) (v : ℕ) : i.delay v = i.delay 0 := by cases i <;> rfl

theorem Move.decreases {s : Items} {t u : Term z} (h : Move s t u) :
    u.delay (s.delay 0) + 1 = t.delay (s.delay 0) := by
  induction h with
  | node h ih => exact ih
  | unit h ih => rw [delay_unit h.nonempty.1,delay_unit h.nonempty.2]; exact ih
  | mark h ih => rw [delay_mark h.nonempty.1,delay_mark h.nonempty.2]; exact ih
  | deep h ih => rw [delay_copy h.nonempty.1,delay_copy h.nonempty.2]; exact ih
  | unit0 | mark0 | copy | om | kf => rfl

end Term
end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.classify
#print axioms LogicUnity.CrossRepo.DeepItems.Term.Move.decreases

