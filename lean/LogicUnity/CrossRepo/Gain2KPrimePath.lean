import LogicUnity.CrossRepo.Gain2StrictDesc

/-! **The K′ descendant** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-HEADER-draft.md`, §3).

`block = node nil (node nil (unit nil (mark kf (copy nil K′))))`, with
`K′ = unit nil (mark nil (copy nil (node nil nil)))` in the copy-head list of block's top
frame (owner form `some 0`, so `K′` is a level-1 unit in the collapse reading).

`desc_KP` exhibits an explicit `Step0`-path (42 steps) from `blockRoot` to

  `KPRoot = node nil (node nil (unit nil (node Lx nil)))`,  `Lx = mark kf (copy nil P1)`,

where `P1 = unit nil (mark nil nil)` is a `K′`-descendant still sitting in the copy-head
list of block's top frame. So `KPRoot`'s unit is a **`unitLeaf` redex over a forest that
contains a level-1 unit**: the forest has block's own shape with `K′` replaced by `P1`.

Route: inside `K′`, copy leaf, copy, request leaf, mark leaf (index 1), `mark0`, request
leaf give `unit nil (node M nil)`, `M = mark nil nil`; its `unitLeaf` child of index 1 is
`unit P1 M`, which reduces (17 steps) to `node P1 nil`. The copy leaf of index 1 at the
top body freezes one `P1` in an inner copy head; the active `P1` is exhausted, a copy
move gives `node (copy nil P1) nil`, the mark leaf of index 1 freezes it under the marker,
the active copy is exhausted again, and `mark0` at the top frame (material `nil`) gives
`node Lx nil`. -/
namespace LogicUnity.CrossRepo.Gain2KPrimePath

open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open Relation

/-- The top frame of `block`: ordinary owner, empty list. -/
def F0 : Cap := ⟨none, .nil⟩

def M : Forest := .mark .nil .nil
def P1 : Items := .unit .nil M
def Lx : Forest := .mark .kf (.copy .nil P1)

/-- The root with forest `Fo` under block's top unit. -/
def rootF (Fo : Forest) : Roots := .node .nil (.node .nil (.unit .nil Fo))

def KPRoot : Roots := rootF (.node Lx .nil)

/-! ### Contexts -/

/-- An Items position with owner form `some 0` under the frame stack `fs`. -/
structure ICtx where
  plug : Items → Roots
  rest : List Cap
  mv : ∀ {k k' : Items}, Term.Move (F0 :: rest) (some 0) k k' → Step0 (plug k) (plug k')
  lm : ∀ {k : Items} {f : ℕ → Items} (_m : ℕ), Term.Lim k f → Step0 (plug k) (plug (f _m))

theorem forest_mv {Fo Fo' : Forest} (h : Term.Move [F0] none Fo Fo') :
    Step0 (rootF Fo) (rootF Fo') :=
  Step0.move (.node (.node (.unit h)))

theorem forest_lm {Fo : Forest} {f : ℕ → Forest} (m : ℕ) (h : Term.Lim Fo f) :
    Step0 (rootF Fo) (rootF (f m)) :=
  Step0.lim (f := fun m => rootF (f m)) m (.node (.node (.unit h)))

set_option linter.unusedVariables false in
/-- The copy-head list of the active body `copy b ·` under the marker `mark l ·`. -/
def copyCtx (l : Forest) (b : Body) : ICtx where
  plug k := rootF (.mark l (.copy b k))
  rest := []
  mv h := forest_mv (.mark (.deep h))
  lm m h := forest_lm (f := fun m => .mark l (.copy b _)) m (.mark (.deep h))

set_option linter.unusedVariables false in
/-- The list under a request `req 0 i ·` in Items position of context `c`. -/
def reqCtx (c : ICtx) (i : Items) : ICtx where
  plug k := c.plug (.req 0 i k)
  rest := c.rest
  mv h := c.mv (.req h)
  lm m h := c.lm (f := fun m => .req 0 i _) m (.req h)

/-- The list under a forest request `req 0 nil ·` in the forest of `unit p ·` at `c`. -/
def unitReqCtx (c : ICtx) (p : Items) : ICtx where
  plug k := c.plug (.unit p (.req 0 .nil k))
  rest := c.rest ++ [⟨some 0, p⟩]
  mv h := c.mv (.unit (by simpa using Term.Move.req h))
  lm m h := c.lm (f := fun m => .unit p (.req 0 .nil _)) m (.unit (.req h))

/-! ### Exhausting `P1` -/

/-- **`P1` reduces to a leaf** in every `some 0` Items context under block's frame. -/
theorem red_P1 (c : ICtx) : ReflTransGen Step0 (c.plug P1) (c.plug (.node .nil .nil)) := by
  -- mark0 in P1's frame: material of `⟨some 0, nil⟩`
  have s1 : Step0 (c.plug P1) (c.plug (.unit .nil (.req 0 .nil .nil))) :=
    c.mv (.unit (Term.Move.mark0 (gs := F0 :: c.rest) (F := ⟨some 0, .nil⟩) (l := .nil)))
  -- request leaf to frame 0 (block's frame, ordinary, empty list)
  have s2 : Step0 (c.plug (.unit .nil (.req 0 .nil .nil)))
      (c.plug (.unit .nil (.node .nil .nil))) :=
    c.mv (.unit (Term.Move.reqLeaf (fs := F0 :: c.rest ++ [⟨some 0, .nil⟩]) (c := 0)
      (i := (.nil : Forest)) (by simp)))
  have s3 : Step0 (c.plug (.unit .nil (.node .nil .nil))) (c.plug (.unit .nil .nil)) :=
    c.lm 0 (.unitLeaf .nil .nil)
  have s4 : Step0 (c.plug (.unit .nil .nil)) (c.plug (.req 0 .nil .nil)) :=
    c.mv .unit0
  have s5 : Step0 (c.plug (.req 0 .nil .nil)) (c.plug (.node .nil .nil)) :=
    c.mv (Term.Move.reqLeaf (fs := F0 :: c.rest) (c := 0) (i := (.nil : Items)) (by simp))
  exact (((((ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5)

/-! ### Phase A: `K′` becomes `node P1 nil` -/

/-- The copy-head list of block's top body. -/
def top : ICtx := copyCtx .kf .nil

theorem phaseA : ReflTransGen Step0 DeepRequests.Block.blockRoot (top.plug (.node P1 .nil)) := by
  let K := DeepRequests.Checks.K'
  have e0 : DeepRequests.Block.blockRoot = top.plug K := rfl
  -- inside K′: frame stack [F0, ⟨some 0, nil⟩]
  have a1 : Step0 (top.plug K) (top.plug (.unit .nil (.mark .nil (.copy .nil .nil)))) :=
    top.lm 0 (.unit (.mark (.copyLeaf .nil .nil)))
  have a2 : Step0 (top.plug (.unit .nil (.mark .nil (.copy .nil .nil))))
      (top.plug (.unit .nil (.mark .nil (.req 0 .nil .nil)))) :=
    top.mv (.unit (.mark (Term.Move.copy (gs := [F0]) (F := ⟨some 0, .nil⟩) (b := .nil))))
  have a3 : Step0 (top.plug (.unit .nil (.mark .nil (.req 0 .nil .nil))))
      (top.plug (.unit .nil (.mark .nil (.node .nil .nil)))) :=
    top.mv (.unit (.mark (Term.Move.reqLeaf (fs := F0 :: top.rest ++ [⟨some 0, .nil⟩]) (c := 0)
      (i := (.nil : Body)) (by simp))))
  have a4 : Step0 (top.plug (.unit .nil (.mark .nil (.node .nil .nil))))
      (top.plug (.unit .nil (.mark M .nil))) :=
    top.lm 1 (.unit (.markLeaf .nil .nil))
  have a5 : Step0 (top.plug (.unit .nil (.mark M .nil)))
      (top.plug (.unit .nil (.req 0 M .nil))) :=
    top.mv (.unit (Term.Move.mark0 (gs := [F0]) (F := ⟨some 0, .nil⟩) (l := M)))
  have a6 : Step0 (top.plug (.unit .nil (.req 0 M .nil)))
      (top.plug (.unit .nil (.node M .nil))) :=
    top.mv (.unit (Term.Move.reqLeaf (fs := F0 :: top.rest ++ [⟨some 0, .nil⟩]) (c := 0) (i := M) (by simp)))
  -- the unitLeaf child of index 1
  have a7 : Step0 (top.plug (.unit .nil (.node M .nil))) (top.plug (.unit P1 M)) :=
    top.lm 1 (.unitLeaf .nil M)
  -- mark0 in the outer frame `⟨some 0, P1⟩`: material `P1`
  have a8 : Step0 (top.plug (.unit P1 M)) (top.plug (.unit P1 (.req 0 .nil P1))) :=
    top.mv (.unit (Term.Move.mark0 (gs := [F0]) (F := ⟨some 0, P1⟩) (l := .nil)))
  have r9 := red_P1 (unitReqCtx top P1)
  have a10 : Step0 (top.plug (.unit P1 (.req 0 .nil (.node .nil .nil))))
      (top.plug (.unit P1 (.req 0 .nil .nil))) :=
    top.lm 0 (.unit (.reqLeaf 0 .nil .nil))
  have a11 : Step0 (top.plug (.unit P1 (.req 0 .nil .nil)))
      (top.plug (.unit P1 (.node .nil .nil))) :=
    top.mv (.unit (Term.Move.reqLeaf (fs := F0 :: top.rest ++ [⟨some 0, P1⟩]) (c := 0)
      (i := (.nil : Forest)) (by simp)))
  have a12 : Step0 (top.plug (.unit P1 (.node .nil .nil))) (top.plug (.unit P1 .nil)) :=
    top.lm 0 (.unitLeaf P1 .nil)
  have a13 : Step0 (top.plug (.unit P1 .nil)) (top.plug (.req 0 P1 P1)) :=
    top.mv .unit0
  have r14 := red_P1 (reqCtx top P1)
  have a15 : Step0 (top.plug (.req 0 P1 (.node .nil .nil))) (top.plug (.req 0 P1 .nil)) :=
    top.lm 0 (.reqLeaf 0 P1 .nil)
  have a16 : Step0 (top.plug (.req 0 P1 .nil)) (top.plug (.node P1 .nil)) :=
    top.mv (Term.Move.reqLeaf (fs := F0 :: top.rest) (c := 0) (i := P1) (by simp))
  rw [e0]
  exact (((((((((((((((ReflTransGen.single a1).tail a2).tail a3).tail a4).tail a5).tail a6).tail
    a7).tail a8).trans r9).tail a10).tail a11).tail a12).tail a13).trans r14).tail a15).tail a16

/-! ### Phase B: freeze `P1` under the marker -/

theorem phaseB : ReflTransGen Step0 (top.plug (.node P1 .nil)) KPRoot := by
  -- copy leaf of index 1: one `P1` frozen in the inner copy head
  have b1 : Step0 (top.plug (.node P1 .nil)) ((copyCtx .kf (.copy .nil P1)).plug P1) :=
    forest_lm (f := fun m => .mark .kf (Term.rep (fun x => .copy x P1) (2^m) .nil)) 1
      (.mark (.copyLeaf .nil P1))
  have r2 := red_P1 (copyCtx .kf (.copy .nil P1))
  have b3 : Step0 ((copyCtx .kf (.copy .nil P1)).plug (.node .nil .nil))
      (rootF (.mark .kf (.copy (.copy .nil P1) .nil))) :=
    forest_lm (f := fun m => .mark .kf (Term.rep (fun x => .copy x .nil) (2^m) (.copy .nil P1))) 0
      (.mark (.copyLeaf (.copy .nil P1) .nil))
  have b4 : Step0 (rootF (.mark .kf (.copy (.copy .nil P1) .nil)))
      (rootF (.mark .kf (.node (.copy .nil P1) .nil))) :=
    forest_mv (.mark (Term.Move.copy (gs := []) (F := F0) (b := .copy .nil P1)))
  -- mark leaf of index 1: `copy nil P1` frozen under the marker
  have b5 : Step0 (rootF (.mark .kf (.node (.copy .nil P1) .nil)))
      ((copyCtx Lx .nil).plug P1) :=
    forest_lm 1 (.markLeaf .kf (.copy .nil P1))
  have r6 := red_P1 (copyCtx Lx .nil)
  have b7 : Step0 ((copyCtx Lx .nil).plug (.node .nil .nil)) (rootF (.mark Lx (.copy .nil .nil))) :=
    forest_lm (f := fun m => .mark Lx (Term.rep (fun x => .copy x .nil) (2^m) .nil)) 0
      (.mark (.copyLeaf .nil .nil))
  have b8 : Step0 (rootF (.mark Lx (.copy .nil .nil))) (rootF (.mark Lx (.node .nil .nil))) :=
    forest_mv (.mark (Term.Move.copy (gs := []) (F := F0) (b := .nil)))
  have b9 : Step0 (rootF (.mark Lx (.node .nil .nil))) (rootF (.mark Lx .nil)) :=
    forest_lm 0 (.markLeaf Lx .nil)
  -- mark0 at block's top frame, material `nil`
  have b10 : Step0 (rootF (.mark Lx .nil)) KPRoot :=
    forest_mv (Term.Move.mark0 (gs := []) (F := F0) (l := Lx))
  exact ((((((((ReflTransGen.single b1).trans r2).tail b3).tail b4).tail b5).trans r6).tail
    b7).tail b8).tail b9 |>.tail b10

/-- **The `K′` descendant.** `KPRoot`, whose unit is a `unitLeaf` redex over the forest
`Lx = mark kf (copy nil P1)` containing the `K′`-descendant `P1`, is a `Step0`-descendant
of `block`. -/
theorem desc_KP : ReflTransGen Step0 DeepRequests.Block.blockRoot KPRoot :=
  phaseA.trans phaseB

/-- A root over an Items term. -/
def rootI (k : Items) : Roots := .node .nil (.node .nil k)

/-- Its `unitLeaf` children (index `m`): `2^m` nested copies of `unit · Lx`. -/
theorem KP_lim : Term.Lim KPRoot
    (fun m => rootI (Term.rep (fun j => .unit j Lx) (2^m) .nil)) :=
  .node (.node (.unitLeaf .nil Lx))

theorem desc_KP_child (m : ℕ) : ReflTransGen Step0 DeepRequests.Block.blockRoot
    (rootI (Term.rep (fun j => .unit j Lx) (2^m) .nil)) :=
  desc_KP.tail (Step0.lim m KP_lim)

theorem KP_ok : KPRoot.Ok DeepRequests.Top 0 := by
  simp [KPRoot, rootF, Lx, P1, M, Term.Ok]

end LogicUnity.CrossRepo.Gain2KPrimePath

#print axioms LogicUnity.CrossRepo.Gain2KPrimePath.desc_KP
#print axioms LogicUnity.CrossRepo.Gain2KPrimePath.desc_KP_child
