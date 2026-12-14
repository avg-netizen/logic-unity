import LogicUnity.CrossRepo.DeepRequestsSyntax
import LogicUnity.Lanes.AstraA3.Placement

/-! Literal row compilation for the request grammar. Emission carries, besides the
registers of `AstraA3.Word`, the stack of unit frames (owner parent, owner index, cut)
that a request row reads. Generated from `DeepItemsEncoding`. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag emptyRegs)

/-- A unit frame: the owner parent, the owner index and the cut (the unit row). -/
structure Fr where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Repr, DecidableEq

namespace Fr
def map (ψ : ℕ → ℕ) (f : Fr) : Fr := ⟨ψ f.a,ψ f.b,ψ f.c⟩
def All (f : Fr) (A : ℕ → Prop) := A f.a ∧ A f.b ∧ A f.c
def dflt : Fr := ⟨0,0,0⟩
end Fr

/-- The frame a request names; out of range it is the zero frame. -/
def look (st : List Fr) (c : ℕ) : Fr := st.getD c Fr.dflt

theorem look_map {ψ : ℕ → ℕ} (h0 : ψ 0 = 0) (st : List Fr) (c : ℕ) :
    look (st.map (Fr.map ψ)) c = (look st c).map ψ := by
  induction st generalizing c with
  | nil => simp [look,Fr.map,Fr.dflt,h0]
  | cons f st ih => cases c with
    | zero => rfl
    | succ c => exact ih c

theorem look_all {A : ℕ → Prop} (h0 : A 0) {st : List Fr} (hs : ∀ f ∈ st, f.All A) (c : ℕ) :
    (look st c).All A := by
  unfold look
  rw [List.getD_eq_getElem?_getD]
  cases h : st[c]? with
  | none => exact ⟨h0,h0,h0⟩
  | some f => exact hs f (List.mem_of_getElem? h)

def reqRow (f : Fr) (p j : ℕ) : Row × ℕ := ([f.a,f.b,f.c,p,j,j+1],3)

inductive Head | node | unit | mark | copy | req (c : ℕ)

namespace Head

def row : Head → Regs → List Fr → ℕ → Row × ℕ
  | .node, e, _, j => nodeRow e.p j
  | .unit, e, _, j => ([e.q,e.p,j,j+1],1)
  | .mark, e, _, j => ([e.r,e.q,e.p,j,j+1],2)
  | .copy, e, _, j => ([e.s,e.r,e.q,e.p,j,j+1],3)
  | .req c, e, st, j => reqRow (look st c) e.p j

/-- An Items list reads only `p` and `q`; under a copy head they are the head and the
marker. -/
def down : Head → Regs → ℕ → Regs
  | .node, e, j => ⟨j,e.p,0,0⟩
  | .unit, e, j => ⟨j,e.p,e.q,0⟩
  | .mark, e, j => ⟨j,e.p,e.q,e.r⟩
  | .copy, e, j => ⟨j,e.p,0,0⟩
  | .req _, e, j => ⟨j,e.p,0,0⟩

/-- A unit opens a frame for its forest. -/
def push : Head → Regs → ℕ → List Fr → List Fr
  | .unit, e, j, st => st ++ [⟨e.q,e.p,j⟩]
  | _, _, _, st => st

theorem map_row {ψ : ℕ → ℕ} {a d j : ℕ} (h : Head) (e : Regs) (st : List Fr)
    (hs : Shift ψ a d) (hj : a ≤ j) :
    mapRow ψ (h.row e st j) = h.row (e.map ψ) (st.map (Fr.map ψ)) (j+d) := by
  have hj' : ψ j = j+d := hs.ge j hj
  have hsuc : ψ (j+1) = j+d+1 := (hs.ge _ (by omega)).trans (by omega)
  cases h with
  | node => exact mapRow_nodeRow hs hj
  | unit | mark | copy => simp [row,mapRow,Regs.map,hj',hsuc]
  | req c => simp [row,reqRow,mapRow,Regs.map,hj',hsuc,look_map hs.z0,Fr.map]

theorem map_down {ψ : ℕ → ℕ} {a d j : ℕ} (h : Head) (e : Regs)
    (hs : Shift ψ a d) (hj : a ≤ j) : (h.down e j).map ψ = h.down (e.map ψ) (j+d) := by
  cases h <;> simp [down,Regs.map,hs.ge j hj,hs.z0]

theorem map_push {ψ : ℕ → ℕ} {a d j : ℕ} (h : Head) (e : Regs) (st : List Fr)
    (hs : Shift ψ a d) (hj : a ≤ j) :
    (h.push e j st).map (Fr.map ψ) = h.push (e.map ψ) (j+d) (st.map (Fr.map ψ)) := by
  cases h <;> simp [push,Regs.map,Fr.map,hs.ge j hj]

theorem row_all {A : ℕ → Prop} (h : Head) (e : Regs) (st : List Fr) (j : ℕ)
    (h0 : A 0) (h1 : A 1) (h2 : A 2) (he : e.All A) (hst : ∀ f ∈ st, f.All A)
    (hj : A j) (hn : A (j+1)) : ∀ v ∈ (h.row e st j).1, A v := by
  rcases he with ⟨hp,hq,hr,hs⟩
  cases h with
  | req c =>
    obtain ⟨fa,fb,fc⟩ := look_all h0 hst c
    simp [row,reqRow]; exact ⟨fa,fb,fc,hp,hj,hn⟩
  | _ => simp [row,nodeRow] <;> (try split) <;> simp_all

theorem down_all {A : ℕ → Prop} (h : Head) (e : Regs) (j : ℕ)
    (h0 : A 0) (he : e.All A) (hj : A j) : (h.down e j).All A := by
  rcases he with ⟨hp,hq,hr,hs⟩
  cases h <;> simp_all [down,Regs.All]

theorem push_all {A : ℕ → Prop} (h : Head) (e : Regs) (j : ℕ) {st : List Fr}
    (he : e.All A) (hst : ∀ f ∈ st, f.All A) (hj : A j) : ∀ f ∈ h.push e j st, f.All A := by
  rcases he with ⟨hp,hq,hr,hs⟩
  cases h <;> simp [push] <;> first | exact hst |
    (intro f hf; rcases hf with hf | rfl; exacts [hst f hf,⟨hq,hp,hj⟩])

end Head

/-- A shiftable row word reading a frame stack. -/
structure FWord where
  size : ℕ
  emit : Regs → List Fr → ℕ → Pat
  len : ∀ e st j, (emit e st j).length = size
  map : ∀ {ψ a d}, Shift ψ a d → ∀ e st j, a ≤ j →
    (emit e st j).map (mapRow ψ) = emit (e.map ψ) (st.map (Fr.map ψ)) (j+d)
  cover : ∀ {A : ℕ → Prop}, A 0 → A 1 → A 2 → ∀ e st j, e.All A → (∀ f ∈ st, f.All A) →
    (∀ v, j ≤ v → v ≤ j+size → A v) → ∀ row ∈ emit e st j, ∀ v ∈ row.1, A v

namespace FWord

def empty : FWord where
  size := 0
  emit _ _ _ := []
  len _ _ _ := rfl
  map _ _ _ _ _ := rfl
  cover := by simp

def join (u v : FWord) : FWord where
  size := u.size+v.size
  emit e st j := u.emit e st j ++ v.emit e st (j+u.size)
  len e st j := by simp [u.len,v.len]
  map hs e st j hj := by
    rw [List.map_append,u.map hs _ _ _ hj,v.map hs _ _ _ (by omega)]
    congr 2; omega
  cover h0 h1 h2 e st j he hst hi r hr := by
    rcases List.mem_append.1 hr with hm | hm
    · exact u.cover h0 h1 h2 _ _ _ he hst (fun v hv hw => hi _ hv (by omega)) r hm
    · exact v.cover h0 h1 h2 _ _ _ he hst (fun v hv hw => hi _ (by omega) (by omega)) r hm

def headed (h : Head) (k : FWord) : FWord where
  size := 1+k.size
  emit e st j := h.row e st j :: k.emit (h.down e j) (h.push e j st) (j+1)
  len e st j := by simp [k.len,Nat.add_comm]
  map hs e st j hj := by
    rw [List.map_cons,h.map_row e st hs hj,k.map hs _ _ _ (by omega),h.map_down e hs hj,
      h.map_push e st hs hj]
    congr 2; omega
  cover h0 h1 h2 e st j he hst hi r hr := by
    rcases List.mem_cons.1 hr with rfl | hm
    · exact h.row_all _ _ _ h0 h1 h2 he hst (hi _ le_rfl (by omega)) (hi _ (by omega) (by omega))
    · exact k.cover h0 h1 h2 _ _ _ (h.down_all _ _ h0 he (hi _ le_rfl (by omega)))
        (h.push_all _ _ he hst (hi _ le_rfl (by omega)))
        (fun v hv hw => hi _ (by omega) (by omega)) r hm

/-- With registers and frames below the floor, a word is a relocatable layout. -/
def layout (u : FWord) (hu : 0 < u.size) (e : Regs) (st : List Fr) (floor : ℕ) (h3 : 3 ≤ floor)
    (he : e.All (· < floor)) (hst : ∀ f ∈ st, f.All (· < floor)) : Layout where
  floor := floor
  width := u.size
  pos := hu
  atRow := u.emit e st
  len := fun _ _ => u.len ..
  bound j hj := u.cover (A := (· ≤ j+u.size)) (by omega) (by omega) (by omega) _ _ _
    (by rcases he with ⟨hp,hq,hr,hs⟩; exact ⟨by omega,by omega,by omega,by omega⟩)
    (fun f hf => by obtain ⟨x,y,z⟩ := hst f hf; exact ⟨by omega,by omega,by omega⟩)
    (fun _ _ h => h)
  move a j d ha hj := by
    rw [u.map (shift_sh (by omega : 3 ≤ a)) _ _ _ hj]
    rcases he with ⟨hp,hq,hr,hs⟩
    have eq : e.map (sh a d) = e := by
      cases e; simp_all [Regs.map,sh,show ∀ v, v < floor → v < a by omega]
    have eqs : st.map (Fr.map (sh a d)) = st := by
      refine (List.map_congr_left (fun f hf => ?_)).trans (List.map_id _)
      obtain ⟨x,y,z⟩ := hst f hf
      cases f; simp_all [Fr.map,sh,show ∀ v, v < floor → v < a by omega]
    rw [eq,eqs]

end FWord

namespace Term

def word : Term z → FWord
  | .nil => .empty
  | .node i k => i.word.join (.headed .node k.word)
  | .unit i l => i.word.join (.headed .unit l.word)
  | .mark l b => l.word.join (.headed .mark b.word)
  | .copy b k => b.word.join (.headed .copy k.word)
  | .req c i k => i.word.join (.headed (.req c) k.word)
  | .om i => i.word.join (.headed .unit (.headed .mark (.headed .unit .empty)))
  | .kf => .headed .mark (.headed .unit .empty)

def rows (t : Roots) := base ++ t.word.emit emptyRegs [] 3

theorem word_size (t : Term z) : t.word.size = t.width := by
  induction t <;> simp_all [word,width,FWord.join,FWord.headed,FWord.empty,Nat.add_assoc]

end Term

/-- Start of the siblings under one head. All complete prefixes include Qi's base. -/
structure Cursor where
  pre : Pat
  e : Regs
  st : List Fr

namespace Cursor

def front (c : Cursor) := base ++ c.pre
def start (c : Cursor) := c.front.length+1
def extra (c : Cursor) (w : FWord) := c.pre ++ w.emit c.e c.st c.start
def read (c : Cursor) (t : Term z) := base ++ c.extra t.word
def addr (c : Cursor) (w : FWord) := c.start+w.size
def enter (c : Cursor) (h : Head) (w : FWord) : Cursor :=
  ⟨c.extra w ++ [h.row c.e c.st (c.addr w)],h.down c.e (c.addr w),h.push c.e (c.addr w) c.st⟩

theorem read_eq (c : Cursor) (t : Term z) :
    c.read t = c.front ++ t.word.emit c.e c.st c.start := by
  simp [read,front,extra,List.append_assoc]

theorem length_extra (c : Cursor) (w : FWord) : (base ++ c.extra w).length+1 = c.addr w := by
  simp [extra,addr,start,front,w.len,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem enter_front (c : Cursor) (h : Head) (w : FWord) :
    (c.enter h w).front = (base ++ c.extra w) ++ [h.row c.e c.st (c.addr w)] := by
  simp [enter,front,List.append_assoc]

theorem enter_start (c : Cursor) (h : Head) (w : FWord) : (c.enter h w).start = c.addr w+1 := by
  rw [start,enter_front,← c.length_extra]; simp [Nat.add_assoc]

theorem start_ge (c : Cursor) : 3 ≤ c.start := by simp [start,front,base]
theorem addr_ge (c : Cursor) (w : FWord) : c.start ≤ c.addr w := Nat.le_add_right ..

theorem read_nil (c : Cursor) : c.read (.nil : Term z) = c.front := by
  simp [read_eq,Term.word,FWord.empty]

private theorem read_head (c : Cursor) (h : Head) (u v : FWord) :
    base ++ c.extra (u.join (.headed h v)) = (c.enter h u).front ++
      v.emit (c.enter h u).e (c.enter h u).st (c.enter h u).start := by
  rw [enter_front,enter_start]
  simp [FWord.join,FWord.headed,enter,extra,addr,List.append_assoc]

theorem read_node (c : Cursor) (i : Term z) (k : Term z.under) :
    c.read (.node i k) = (c.enter .node i.word).read k := by
  rw [read_eq _ k]; exact c.read_head .node i.word k.word

theorem read_unit (c : Cursor) (i : Items) (l : Forest) :
    c.read (.unit i l) = (c.enter .unit i.word).read l := by
  rw [read_eq _ l]; exact c.read_head .unit i.word l.word

theorem read_mark (c : Cursor) (l : Forest) (b : Body) :
    c.read (.mark l b) = (c.enter .mark l.word).read b := by
  rw [read_eq _ b]; exact c.read_head .mark l.word b.word

theorem read_copy (c : Cursor) (b : Body) (k : Items) :
    c.read (.copy b k) = (c.enter .copy b.word).read k := by
  rw [read_eq _ k]; exact c.read_head .copy b.word k.word

theorem read_req (c : Cursor) (r : ℕ) (i : Term z) (k : Items) :
    c.read (.req r i k) = (c.enter (.req r) i.word).read k := by
  rw [read_eq _ k]; exact c.read_head (.req r) i.word k.word

def Bounded (c : Cursor) := c.e.All (· < c.start) ∧ ∀ f ∈ c.st, f.All (· < c.start)

theorem bounded_enter (c : Cursor) (h : Head) (w : FWord) (hc : c.Bounded) :
    (c.enter h w).Bounded := by
  unfold Bounded; rw [enter_start]
  rcases hc with ⟨⟨hp,hq,hr,hs⟩,hst⟩
  have hg := c.addr_ge w
  refine ⟨h.down_all _ _ (by omega) ⟨by omega,by omega,by omega,by omega⟩ (by omega),?_⟩
  apply h.push_all _ _ ⟨by omega,by omega,by omega,by omega⟩ _ (by omega)
  intro f hf; obtain ⟨x,y,z⟩ := hst f hf; exact ⟨by omega,by omega,by omega⟩

def root : Cursor := ⟨[],emptyRegs,[]⟩

end Cursor

/-- An Items owner: an ordinary node row or a row in request form, placed after the
prefix `before`, with the frames `st` enclosing its list. -/
structure Owner where
  before : Pat
  parent : ℕ
  st : List Fr
  form : Form
  ge : 3 ≤ parent
  lt : parent < (base ++ before).length+1
  below : ∀ f ∈ st, f.All (· ≤ parent)

namespace Owner
def idx (o : Owner) := (base ++ o.before).length+1

def row (o : Owner) : Row × ℕ :=
  match o.form with
  | none => nodeRow o.parent o.idx
  | some c => reqRow (look o.st c) o.parent o.idx

def cursor (o : Owner) : Cursor :=
  ⟨o.before ++ [o.row],⟨o.idx,o.parent,0,0⟩,o.st⟩

theorem start (o : Owner) : o.cursor.start = o.idx+1 := by
  simp [cursor,Cursor.start,Cursor.front,idx,List.length_append,Nat.add_assoc]

end Owner

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.word_size
#print axioms LogicUnity.CrossRepo.DeepRequests.FWord.layout
