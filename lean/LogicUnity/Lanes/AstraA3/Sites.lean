import LogicUnity.Lanes.AstraA3.OwnerForest
import LogicUnity.Lanes.AstraA3.NormalForm

namespace LogicUnity.Lanes.AstraA3
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators

def addCopies (b : Body) : ℕ → Body
  | 0 => b
  | n+1 => .copy (addCopies b n)

theorem addCopies_size (b : Body) (d : ℕ) : (addCopies b d).word.size = b.word.size+d := by
  induction d with
  | zero => simp [addCopies]
  | succ d ih => simp [addCopies,Term.word,Word.join,Word.headed,Word.empty,ih,Nat.add_assoc]

theorem addCopies_emit (b : Body) (d : ℕ) (e : Regs) (j : ℕ) :
    (addCopies b d).word.emit e j = b.word.emit e j ++
      CopyChild.heads [e.s,e.r,e.q,e.p] 3 (j+b.word.size) d := by
  induction d with
  | zero => simp [addCopies,CopyChild.heads]
  | succ d ih =>
    simp [addCopies,Term.word,Word.join,Word.headed,Word.empty,Tag.row,ih,addCopies_size,
      CopyChild.heads,Nat.add_assoc,List.append_assoc]

def siteTerm (s : Flat.Site) (d : ℕ) : Roots := atUnit (from5 s.roots .roots) (from5 s.items .items)
  (.mark (from5 s.forest .forest) (addCopies (from5 s.kids .body) d))

theorem cursor_regs (c : Cursor) (h : Tag) (w : Word) : (c.enter h w).e = h.down c.e (c.addr w) := rfl

theorem site_rows (s : Flat.Site) (d : ℕ) : (siteTerm s d).rows = s.rows d := by
  let r := from5 s.roots .roots
  let i := from5 s.items .items
  let l := from5 s.forest .forest
  let b := from5 s.kids .body
  let c := markerCursor r i l
  have old : c.read b = s.stem := by
    rw [← read_at_marker]
    exact (from5_roots (atSite_top s.roots_ok s.items_ok (.tr s.forest_ok s.kids_ok))).1
  have hr : r.word.size = size5 s.roots := (admits_top s.roots_ok).size
  have hi : i.word.size = size5 s.items := ((admits5 _).1 s.items_ok).size
  have hl : l.word.size = size5 s.forest := ((admits5 _).2.1 s.forest_ok).size
  have hk : b.word.size = size5 s.kids := ((admits5 _).2.2 s.kids_ok).2.size
  have regs : c.e = ⟨s.a,s.c,s.y,s.x⟩ := by
    simp only [c,markerCursor,cursor_regs,Tag.down,Cursor.addr,Cursor.enter_start]
    change (⟨3+r.word.size+1+0+1+i.word.size+1+l.word.size,3+r.word.size+1+0+1+i.word.size,
      3+r.word.size+1+0,3+r.word.size⟩ : Regs) = _
    simp [hr,hi,hl,Flat.Site.a,Flat.Site.c,Flat.Site.y,Flat.Site.x]
  have start : c.start = s.a+1 := by
    have e : c.start = c.e.p+1 := Cursor.enter_start ..
    rw [e,regs]
  change (atUnit r i (.mark l (addCopies b d))).rows = _
  rw [read_at_marker]; change c.read (addCopies b d) = _
  rw [Cursor.read_eq,addCopies_emit,← List.append_assoc,← Cursor.read_eq,old,regs,start,hk]
  rfl

/-- Direct connection to A-R37's Flat.Site row function, with arbitrary U5
children before the first K. -/
theorem site_rank (s : Flat.Site) (d : ℕ) : HasRankRaw (s.rows d) (siteTerm s d).eval.val :=
  site_rows s d ▸ (siteTerm s d).rank

/-- Start at the predecessor's literal three-copy row function on a variable
incoming forest. The first positive E child of its M image has a constant rank
over all old incoming forests and all old preceding roots. -/
theorem site_three_child {r l : U5} (hr : Top5 r) (hl : WfF5 l) :
    let s : Flat.Site := ⟨r,.nil,l,.nil,hr,.nil,hl,.nil⟩
    ∃ q, Raw.case (s.rows 3) = .M ∧ M (s.rows 3) = some q ∧ Raw.case q = .limit ∧
      E q 1 = some (oldTwo r .nil l) ∧ HasRankRaw (oldTwo r .nil l) (twoValue 0) := by
  let s : Flat.Site := ⟨r,.nil,l,.nil,hr,.nil,hl,.nil⟩
  have e := flat_to_markerSeq (from5 r .roots) (from5 l .forest) 2
  change ∃ q, Raw.case (s.rows 3) = .M ∧ _
  rw [← site_rows s 3]
  exact ⟨_,e.1,e.2.1,e.2.2.1,e.2.2.2 1,raw_two_reduced hr .nil hl⟩

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.site_rank
#print axioms LogicUnity.Lanes.AstraA3.site_three_child
