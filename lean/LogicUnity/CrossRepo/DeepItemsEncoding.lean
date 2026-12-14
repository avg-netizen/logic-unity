import LogicUnity.CrossRepo.DeepItemsSyntax
import LogicUnity.Lanes.AstraA3.Placement
import LogicUnity.CrossRepo.ForeignItemAtom

/-! Literal row compilation for Items with a relocatable foreign atom.
The row-word algebra is shared with the original compiler. -/
namespace LogicUnity.CrossRepo.DeepItems
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)

def Term.word : Term z → Word
  | .nil => .empty
  | .node i k => i.word.join (.headed .node k.word)
  | .unit i l => i.word.join (.headed .unit l.word)
  | .mark l b => l.word.join (.headed .mark b.word)
  | .copy b k => b.word.join (.headed .copy k.word)
  | .omega => .headed .unit (.headed .mark (.headed .unit .empty))
  | .om i => i.word.join LogicUnity.CrossRepo.ForeignItemAtom.word
  | .kf => .headed .mark (.headed .unit .empty)

def Term.rows (t : Roots) := base ++ t.word.emit emptyRegs 3

theorem Term.word_size (t : Term z) : t.word.size = t.width := by
  induction t <;> simp_all [word,width,Word.join,Word.headed,Word.empty,Nat.add_assoc,
    LogicUnity.CrossRepo.ForeignItemAtom.word]

@[simp] theorem Term.word_ofOld (t : LogicUnity.Lanes.AstraA3.Term z) :
    (Term.ofOld t).word = t.word := by
  induction t <;> simp_all [ofOld,word,LogicUnity.Lanes.AstraA3.Term.word]

/-- Start of the siblings under one head. All complete prefixes include Qi's base. -/
structure Cursor where
  pre : Pat
  e : Regs

namespace Cursor

def front (c : Cursor) := base ++ c.pre
def start (c : Cursor) := c.front.length+1
def extra (c : Cursor) (w : Word) := c.pre ++ w.emit c.e c.start
def read (c : Cursor) (t : Term z) := base ++ c.extra t.word
def addr (c : Cursor) (w : Word) := c.start+w.size
def enter (c : Cursor) (h : Tag) (w : Word) : Cursor :=
  ⟨c.extra w ++ [h.row c.e (c.addr w)],h.down c.e (c.addr w)⟩

theorem read_eq (c : Cursor) (t : Term z) : c.read t = c.front ++ t.word.emit c.e c.start := by
  simp [read,front,extra,List.append_assoc]

theorem length_extra (c : Cursor) (w : Word) : (base ++ c.extra w).length+1 = c.addr w := by
  simp [extra,addr,start,front,w.len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem enter_front (c : Cursor) (h : Tag) (w : Word) :
    (c.enter h w).front = (base ++ c.extra w) ++ [h.row c.e (c.addr w)] := by
  simp [enter,front,List.append_assoc]

theorem enter_start (c : Cursor) (h : Tag) (w : Word) : (c.enter h w).start = c.addr w+1 := by
  rw [start,enter_front,← c.length_extra]; simp [Nat.add_assoc]

theorem start_ge (c : Cursor) : 3 ≤ c.start := by simp [start,front,base]
theorem addr_ge (c : Cursor) (w : Word) : c.start ≤ c.addr w := Nat.le_add_right ..

theorem read_nil (c : Cursor) : c.read (.nil : Term z) = c.front := by simp [read_eq,Term.word,Word.empty]

theorem read_node (c : Cursor) (i : Term z) (k : Term z.under) :
    c.read (.node i k) = (c.enter .node i.word).read k := by
  simp only [read_eq,enter_front,enter_start]
  simp [Term.word,Word.join,Word.headed,enter,extra,addr,front,List.append_assoc]

theorem read_unit (c : Cursor) (i : Items) (l : Forest) :
    c.read (.unit i l) = (c.enter .unit i.word).read l := by
  simp only [read_eq,enter_front,enter_start]
  simp [Term.word,Word.join,Word.headed,enter,extra,addr,front,List.append_assoc]

theorem read_mark (c : Cursor) (l : Forest) (b : Body) :
    c.read (.mark l b) = (c.enter .mark l.word).read b := by
  simp only [read_eq,enter_front,enter_start]
  simp [Term.word,Word.join,Word.headed,enter,extra,addr,front,List.append_assoc]

theorem read_copy (c : Cursor) (b : Body) (k : Term .kids) :
    c.read (.copy b k) = (c.enter .copy b.word).read k := by
  simp only [read_eq,enter_front,enter_start]
  simp [Term.word,Word.join,Word.headed,enter,extra,addr,front,List.append_assoc]

/-- The pair after a list: the unit and marker rows of the list, then one short row. -/
theorem read_om (c : Cursor) (i : Items) :
    c.read (.om i) = c.read (.unit i (.mark .nil .nil)) ++
      [([c.addr i.word,c.addr i.word+1,c.addr i.word+2,c.addr i.word+3],1)] := by
  simp [read_eq,Term.word,Word.join,Word.headed,Word.empty,addr,Tag.row,Tag.down,
    LogicUnity.CrossRepo.ForeignItemAtom.word,List.append_assoc,Nat.add_assoc]
/-- The forest element after a unit gives the rows of the pair after the list. -/
theorem read_unit_kf (c : Cursor) (i : Items) : c.read (.unit i .kf) = c.read (.om i) := by
  simp [read_eq,Term.word,Word.join,Word.headed,Word.empty,addr,Tag.row,Tag.down,
    LogicUnity.CrossRepo.ForeignItemAtom.word,List.append_assoc,Nat.add_assoc]
/-- The forest element is the marker row of an empty marker followed by one short row. -/
theorem read_kf (c : Cursor) :
    c.read .kf = (c.enter .mark (Term.nil : Forest).word).front ++
      [([c.e.p,c.start,c.start+1,c.start+2],1)] := by
  simp [read_eq,enter,Term.word,Word.join,Word.headed,Word.empty,extra,addr,front,
    Tag.row,Tag.down,List.append_assoc,Nat.add_assoc]
def Bounded (c : Cursor) := c.e.All (· < c.start)

theorem bounded_enter (c : Cursor) (h : Tag) (w : Word) (hc : c.Bounded) : (c.enter h w).Bounded := by
  unfold Bounded; rw [enter_start]
  rcases hc with ⟨hp,hq,hr,hs⟩
  have hg := c.addr_ge w
  exact h.down_all _ _ (by omega) ⟨by omega,by omega,by omega,by omega⟩ (by omega)

def root : Cursor := ⟨[],emptyRegs⟩

end Cursor

/-- An ordinary owner starts immediately after the prefix indicated here. -/
structure Owner where
  before : Pat
  parent : ℕ
  ge : 3 ≤ parent
  lt : parent < (base ++ before).length+1

namespace Owner
def idx (o : Owner) := (base ++ o.before).length+1
def cursor (o : Owner) : Cursor :=
  ⟨o.before ++ [nodeRow o.parent o.idx],⟨o.idx,o.parent,0,0⟩⟩

theorem start (o : Owner) : o.cursor.start = o.idx+1 := by
  simp [cursor,Cursor.start,Cursor.front,idx,List.length_append,Nat.add_assoc]

end Owner

/-- The captured source is retained through a forest and all its marker bodies. -/
structure Placed (z : Zone) (s : Items) (c : Cursor) : Prop where
  bound : c.Bounded
  parent : z ≠ .roots → 3 ≤ c.e.p
  owner : z = .items → ∃ o : Owner, c = o.cursor
  forest : z = .forest → ∃ o : Owner, c = o.cursor.enter .unit s.word
  body : z = .body → ∃ (o : Owner) (l : Forest), c = (o.cursor.enter .unit s.word).enter .mark l.word

namespace Placed

theorem root : Placed .roots .nil Cursor.root := by
  exact ⟨by simp [Cursor.Bounded,Cursor.root,emptyRegs,Regs.All,Cursor.start,Cursor.front,base],by simp,by simp,by simp,by simp⟩

theorem node {s : Items} {c : Cursor} (hc : Placed z s c) (i : Term z) :
    Placed z.under .nil (c.enter .node i.word) := by
  have hg := c.start_ge.trans (c.addr_ge i.word)
  refine ⟨c.bounded_enter _ _ hc.bound,fun _ => hg,?_,?_,?_⟩
  · intro hz
    have hnr : z ≠ .roots := by rintro rfl; contradiction
    have hp := hc.parent hnr
    have hlt : c.e.p < c.addr i.word := hc.bound.1.trans_le (c.addr_ge _)
    let o : Owner := ⟨c.extra i.word,c.e.p,hp,by rwa [c.length_extra]⟩
    refine ⟨o,?_⟩
    have e : o.idx = c.addr i.word := c.length_extra _
    change Cursor.mk _ _ = Cursor.mk (c.extra i.word ++ [nodeRow c.e.p o.idx]) ⟨o.idx,c.e.p,0,0⟩
    rw [e]; rfl
  · cases z <;> simp [Zone.under]
  · cases z <;> simp [Zone.under]

theorem unit {s : Items} {c : Cursor} (hc : Placed .items s c) (i : Items) :
    Placed .forest i (c.enter .unit i.word) := by
  obtain ⟨o,ho⟩ := hc.owner rfl
  exact ⟨c.bounded_enter _ _ hc.bound,fun _ => c.start_ge.trans (c.addr_ge _),
    by simp,fun _ => ⟨o,ho ▸ rfl⟩,by simp⟩

theorem mark {s : Items} {c : Cursor} (hc : Placed .forest s c) (l : Forest) :
    Placed .body s (c.enter .mark l.word) := by
  obtain ⟨o,ho⟩ := hc.forest rfl
  exact ⟨c.bounded_enter _ _ hc.bound,fun _ => c.start_ge.trans (c.addr_ge _),
    by simp,by simp,fun _ => ⟨o,l,ho ▸ rfl⟩⟩

/-- The nodes under a copy head are placed like the children of an ordinary node. -/
theorem copy {s : Items} {c : Cursor} (hc : Placed .body s c) (b : Body) :
    Placed .kids .nil (c.enter .copy b.word) :=
  ⟨c.bounded_enter _ _ hc.bound,fun _ => c.start_ge.trans (c.addr_ge _),by simp,by simp,by simp⟩
end Placed

/-- The two compilers share their raw cursor representation. -/
def Cursor.toOld (c : Cursor) : LogicUnity.Lanes.AstraA3.Cursor := ⟨c.pre,c.e⟩

def Owner.toOld (o : Owner) : LogicUnity.Lanes.AstraA3.Owner :=
  ⟨o.before,o.parent,o.ge,o.lt⟩

theorem Owner.cursor_toOld (o : Owner) : o.cursor.toOld = o.toOld.cursor := rfl

theorem Cursor.read_ofOld (c : Cursor) (t : LogicUnity.Lanes.AstraA3.Term z) :
    c.read (Term.ofOld t) = c.toOld.read t := by
  simp only [read,extra,Term.word_ofOld]
  rfl

end LogicUnity.CrossRepo.DeepItems

#print axioms LogicUnity.CrossRepo.DeepItems.Term.word_size
#print axioms LogicUnity.CrossRepo.DeepItems.Term.word_ofOld
#print axioms LogicUnity.CrossRepo.DeepItems.Placed.node
#print axioms LogicUnity.CrossRepo.DeepItems.Placed.unit
#print axioms LogicUnity.CrossRepo.DeepItems.Placed.mark
