-- Origin: logic-unity, module LogicUnity.CrossRepo.DotConeForestSyntax; 113 of 595 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.Lanes.AstraA3.Syntax

/-! # DotConeForestSyntax

14 of the 82 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotConeForest:
`Term`, `Items`, `Forest`, `Body`, `Form`, `Term.pending`, `Cap`, `Term.lift`, `Term.X`, `Term.rep`,
`Term.rep_succ`, `Term.Move`, `Term.Lim`, `Term.under_inner`.
-/

namespace LogicUnity.CrossRepo.DotConeForest

open LogicUnity.Lanes.AstraA3 (Zone)

inductive Term : Zone → Type
  | nil {z} : Term z
  | node {z} (i : Term z) (k : Term z.under) : Term z
  | unit (i : Term .items) (l : Term .forest) : Term .items
  | mark (l : Term .forest) (b : Term .body) : Term .forest
  /-- A copy head over the body `b` with an Items list `k` under the head. -/
  | copy (b : Term .body) (k : Term .items) : Term .body
  /-- A copy request of the unit frame at absolute level `c`, after the siblings `i`,
  with the Items list `k` under it. -/
  | req {z} (c : ℕ) (i : Term z) (k : Term .items) : Term z
  /-- The three rows of a pair placed after an Items list. -/
  | om (i : Term .items) : Term .items
  /-- The marker and short row of a pair, as a forest element. -/
  | kf : Term .forest
  /-- A closed pending forest of at least two sibling donor pairs. -/
  | donors (extra : ℕ) : Term .forest
  deriving Repr

abbrev Items := Term .items

abbrev Forest := Term .forest

abbrev Body := Term .body

/-- The owner form of an Items list: `none` for an ordinary node row, `some c` for a
row in request form with cap `c` (a request, or a copy head with `c` its innermost
frame). -/
abbrev Form := Option ℕ

/-- A pending forest with exactly the given number of donor pairs. -/
def Term.pending : ℕ → Forest
  | 0 => .nil
  | 1 => .kf
  | n+2 => .donors n

/-- A captured frame: the owner form of the unit's list and the list itself. -/
structure Cap where
  form : Form
  list : Items
  deriving Repr

namespace Term

/-- Raise every request level `≥ a` by `δ`. -/
def lift (a δ : ℕ) : Term z → Term z
  | .nil => .nil
  | .node i k => .node (lift a δ i) (lift a δ k)
  | .unit i l => .unit (lift a δ i) (lift a δ l)
  | .mark l b => .mark (lift a δ l) (lift a δ b)
  | .copy b k => .copy (lift a δ b) (lift a δ k)
  | .req c i k => .req (if c < a then c else c + δ) (lift a δ i) (lift a δ k)
  | .om i => .om (lift a δ i)
  | .kf => .kf
  | .donors n => .donors n

/-- The material of a captured owner hung after the siblings `i`. In the zones without
units (`roots`, `kids`) no frame exists; the value there is irrelevant. -/
def X : {z : Zone} → Form → Term z → Items → Term z
  | _, some c, i, k => .req c i k
  | .items, none, i, k => .node i k
  | .forest, none, i, k => .node i k
  | .body, none, i, k => .node i k
  | .roots, none, i, _ => i
  | .kids, none, i, _ => i

def rep (h : Term z → Term z) (n : ℕ) (i : Term z) := h^[n] i

theorem rep_succ (h : Term z → Term z) (n : ℕ) (i : Term z) :
    rep h (n+1) i = h (rep h n i) := Function.iterate_succ_apply' ..

/-- One step of M on the grammar. `fs` are the enclosing unit frames, outermost first;
`own` is the owner form of the current Items list (used in the Items zone only). -/
inductive Move : {z : Zone} → List Cap → Form → Term z → Term z → Prop
  | node {fs own} {i : Term z} {k k' : Term z.under} :
      Move fs none k k' → Move fs own (.node i k) (.node i k')
  | req {fs own c} {i : Term z} {k k' : Items} :
      Move fs (some c) k k' → Move fs own (.req c i k) (.req c i k')
  | unit {fs own} {i : Items} {l l' : Forest} :
      Move (fs ++ [⟨own,i⟩]) own l l' → Move fs own (.unit i l) (.unit i l')
  | mark {fs own} {l : Forest} {b b' : Body} :
      Move fs own b b' → Move fs own (.mark l b) (.mark l b')
  | deep {fs own} {b : Body} {k k' : Items} :
      Move fs (some (fs.length-1)) k k' → Move fs own (.copy b k) (.copy b k')
  | unit0 {fs own} {i : Items} : Move fs own (.unit i .nil) (X own i i)
  | mark0 {gs : List Cap} {F : Cap} {own} {l : Forest} :
      Move (gs ++ [F]) own (.mark l .nil) (X F.form l (F.list.lift gs.length 1))
  | copy {gs : List Cap} {F : Cap} {own} {b : Body} :
      Move (gs ++ [F]) own (.copy b .nil) (X F.form b (F.list.lift gs.length 1))
  /-- New (a): an exposed request materializes the captured list of its frame. -/
  | reqLeaf {fs own c} {i : Term z} (h : c < fs.length) :
      Move fs own (.req c i .nil)
        (X (fs[c]'h).form i ((fs[c]'h).list.lift c (fs.length-c)))
  /-- Four M calls: the pair becomes a unit over the list whose marker body is a copy
  head with the material of the list under it. -/
  | om {fs own} {i : Items} :
      Move fs own (.om i) (.unit i (.mark .nil (.copy .nil (X own .nil (i.lift fs.length 1)))))
  | kf {gs : List Cap} {F : Cap} {own} :
      Move (gs ++ [F]) own .kf (.mark .nil (.copy .nil (X F.form .nil (F.list.lift gs.length 1))))

  /-- The new comparison rule: the older pending forest stays under the
  earlier unit AND is recopied under a newly materialized owner. -/
  | donors {fs own} (n : ℕ) :
      Move fs own (.donors n)
        (.mark (pending (n+1)) (.copy .nil (.unit .nil (pending (n+1)))))

inductive Lim : {z : Zone} → Term z → (ℕ → Term z) → Prop
  | node {i : Term z} {k : Term z.under} {f} :
      Lim k f → Lim (.node i k) (fun m => .node i (f m))
  | req {c} {i : Term z} {k : Items} {f} :
      Lim k f → Lim (.req c i k) (fun m => .req c i (f m))
  | unit {i : Items} {l : Forest} {f} : Lim l f → Lim (.unit i l) (fun m => .unit i (f m))
  | mark {l : Forest} {b : Body} {f} : Lim b f → Lim (.mark l b) (fun m => .mark l (f m))
  | deep {b : Body} {k : Items} {f} :
      Lim k f → Lim (.copy b k) (fun m => .copy b (f m))
  | nodeLeaf (i : Term z) (k : Term z.under) :
      Lim (.node i (.node k .nil)) (fun m => rep (fun j => .node j k) (2^m) i)
  /-- New (a): a last leaf under a request repeats the request. -/
  | reqLeaf (c : ℕ) (i : Term z) (k : Items) :
      Lim (.req c i (.node k .nil)) (fun m => rep (fun j => .req c j k) (2^m) i)
  | unitLeaf (i : Items) (l : Forest) :
      Lim (.unit i (.node l .nil)) (fun m => rep (fun j => .unit j l) (2^m) i)
  | markLeaf (l : Forest) (b : Body) :
      Lim (.mark l (.node b .nil)) (fun m => rep (fun j => .mark j b) (2^m) l)
  | copyLeaf (b : Body) (k : Items) :
      Lim (.copy b (.node k .nil)) (fun m => rep (fun x => .copy x k) (2^m) b)

theorem under_inner (z : Zone) : ¬ (z.under = .forest ∨ z.under = .body) := by
  cases z <;> simp [Zone.under]

end Term

end LogicUnity.CrossRepo.DotConeForest
