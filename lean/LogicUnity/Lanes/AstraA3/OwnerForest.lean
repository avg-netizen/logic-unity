import LogicUnity.Lanes.AstraA3.Embedding

namespace LogicUnity.Lanes.AstraA3
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

/-- Concatenation of siblings in a single position. -/
def Term.append (i : Term z) : Term z → Term z
  | .nil => i
  | .node j k => .node (i.append j) k
  | .unit j l => .unit (i.append j) l
  | .mark j b => .mark (i.append j) b
  | .copy j => .copy (i.append j)

theorem Term.append_size (i t : Term z) : (i.append t).word.size = i.word.size+t.word.size := by
  induction t <;> simp_all [append,word,Word.join,Word.headed,Word.empty,Nat.add_assoc]

theorem Term.append_emit (i t : Term z) (e : Regs) (j : ℕ) :
    (i.append t).word.emit e j = i.word.emit e j ++ t.word.emit e (j+i.word.size) := by
  induction t <;> simp_all [append,word,Word.join,Word.headed,Word.empty,append_size,List.append_assoc,Nat.add_assoc]

/-- Cursor just after the final T of the placed marker. -/
def markerCursor (r : Roots) (i : Items) (l : Forest) :=
  (((Cursor.root.enter .node r.word).enter .node Word.empty).enter .unit i.word).enter .mark l.word

theorem read_at_marker (r : Roots) (i : Items) (l : Forest) (b : Body) :
    (atUnit r i (.mark l b)).rows = (markerCursor r i l).read b := by
  change Cursor.root.read (.node r (.node .nil (.unit i (.mark l b)))) = _
  rw [Cursor.read_node,Cursor.read_node]
  let c := (Cursor.root.enter .node r.word).enter .node Word.empty
  change c.read (Term.unit i (Term.mark l b)) = _
  rw [Cursor.read_unit,Cursor.read_mark]; rfl

theorem marker_parent (r : Roots) (i : Items) (l : Forest) :
    (markerCursor r i l).e.p = 6+r.word.size+i.word.size+l.word.size := by
  change (((Cursor.root.enter .node r.word).enter .node Word.empty).enter .unit i.word).addr l.word = _
  simp only [Cursor.addr,Cursor.enter_start]
  change 3+r.word.size+1+0+1+i.word.size+1+l.word.size = _; omega

def tailLift : TailTerm → Roots
  | .core x _ => from5 x .roots
  | .tail r i l k .. =>
    atUnit (from5 r .roots) (from5 i .items) (.mark (from5 l .forest) (.node (.copy (from5 k .body)) .nil))

theorem tailLift_rows (t : TailTerm) : (tailLift t).rows = t.rows := by
  cases t with
  | core x h => exact (from5_roots h).1
  | tail r i l k hr hi hl hk =>
    let r' := from5 r .roots
    let i' := from5 i .items
    let l' := from5 l .forest
    let b := Term.copy (from5 k .body)
    let c := markerCursor r' i' l'
    have old : c.read b = pat5 (atSite r i (.trc l k)) := by
      rw [← read_at_marker]
      exact (from5_roots (atSite_top hr hi (WfF5.trc hl hk))).1
    have a : c.e.p = markerIndex r i l := by
      rw [show c.e.p = _ from marker_parent r' i' l']
      unfold r' i' l' markerIndex
      rw [(admits_top hr).size,((admits5 i).1 hi).size,((admits5 l).2.1 hl).size]
    have j : c.addr b.word = (pat5 (atSite r i (.trc l k))).length+1 := by
      rw [← old]; exact (c.length_extra _).symm
    change (atUnit r' i' (.mark l' (.node b .nil))).rows = tailPat r i l k
    rw [read_at_marker,Cursor.read_leaf]
    change c.read b ++ [nodeRow c.e.p (c.addr b.word)] = _
    rw [old,a,j]; rfl

/-- The child corresponding to one of A-R37's double-copy owners. -/
def ownerItems : Items := .unit .nil (.mark .nil (bare 2))
def ownerKids (n : ℕ) : Term .kids := Term.rep (fun j => .node j ownerItems) n .nil

theorem owner_block_emit (e : Regs) (j : ℕ) :
    (Word.headed .node ownerItems.word).emit e j = ownerBlock e.p j := rfl

theorem ownerKids_size (n : ℕ) : (ownerKids n).word.size = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ownerKids at *; rw [Term.rep_succ]
    change (Term.rep _ n _).word.size+5 = _
    rw [ih,Nat.mul_succ]

theorem ownerKids_emit (n : ℕ) (e : Regs) (j : ℕ) :
    (ownerKids n).word.emit e j = (ownerLayout e.p).blocks j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Term.rep _ (n+1) _).word.emit e j = _
    rw [Term.rep_succ]
    change (ownerKids n).word.emit e j ++ (Word.headed .node ownerItems.word).emit e (j+(ownerKids n).word.size) = _
    rw [ih,ownerKids_size,owner_block_emit]; rfl

/-- Literal embedding of the predecessor's OwnerForest, including its TailTerm base. -/
def ownerLift : OwnerForest → Roots
  | .start t => tailLift t
  | .root p n k _ => .node (ownerLift p) ((ownerKids n).append (from5 k .kids))

theorem ownerLift_rows (p : OwnerForest) : (ownerLift p).rows = p.rows := by
  induction p with
  | start t =>
    rw [ownerLift,tailLift_rows]
    cases t with
    | core x h => simp [OwnerForest.rows,OwnerForest.extra,TailTerm.rows,pat5,base]
    | tail r i l k _ _ _ _ => simp [OwnerForest.rows,OwnerForest.extra,TailTerm.rows,tailPat,pat5,base]
  | root p n k hk ih =>
    let r := ownerLift p
    let a := 3+r.word.size
    have h : (base ++ p.extra).length+1 = a := by
      rw [← show r.rows = base ++ p.extra from ih]
      simp [Term.rows,a,r.word.len,base]; omega
    have he := ((admits5 k).2.2 hk).1.rows (⟨a,0,0,0⟩ : Regs) (a+1+5*n)
    change _ = enc5 k a 0 0 (a+1+5*n) at he
    change (Term.node r ((ownerKids n).append (from5 k .kids))).rows = _
    rw [← show ∀ t : Roots, Cursor.root.read t = t.rows from fun _ => rfl]
    rw [Cursor.read_node,Cursor.read_eq,Cursor.enter_front,Cursor.enter_start]
    change (r.rows ++ [nodeRow 0 a]) ++ ((ownerKids n).append (from5 k .kids)).word.emit ⟨a,0,0,0⟩ (a+1) = _
    rw [Term.append_emit (ownerKids n) (from5 k .kids),ownerKids_emit,ownerKids_size]
    rw [show r.rows = base ++ p.extra from ih]
    change _ = base ++ (p.extra ++ ((owners n).withKids k).atRow ((base ++ p.extra).length+1))
    rw [h]; simp only [Layout.withKids,owners_rows,owners_width]
    rw [he]
    simp [List.append_assoc,Nat.add_assoc]

theorem ownerLift_value (p : OwnerForest) : (ownerLift p).eval.val = p.value := by
  have h := (ownerLift p).rank
  rw [ownerLift_rows] at h
  exact hasRankRaw_unique h p.rank.2

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.tailLift_rows
#print axioms LogicUnity.Lanes.AstraA3.ownerLift_rows
#print axioms LogicUnity.Lanes.AstraA3.ownerLift_value
