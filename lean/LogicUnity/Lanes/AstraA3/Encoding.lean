import LogicUnity.Lanes.AstraA3.Syntax

namespace LogicUnity.Lanes.AstraA3
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

structure Regs where
  p : ℕ
  q : ℕ := 0
  r : ℕ := 0
  s : ℕ := 0
  deriving Repr

def Regs.map (e : Regs) (ψ : ℕ → ℕ) : Regs := ⟨ψ e.p,ψ e.q,ψ e.r,ψ e.s⟩
def Regs.All (e : Regs) (A : ℕ → Prop) := A e.p ∧ A e.q ∧ A e.r ∧ A e.s

inductive Tag | node | unit | mark | copy deriving Repr

def Tag.row (h : Tag) (e : Regs) (j : ℕ) : Row × ℕ :=
  match h with
  | .node => nodeRow e.p j
  | .unit => ([e.q,e.p,j,j+1],1)
  | .mark => ([e.r,e.q,e.p,j,j+1],2)
  | .copy => ([e.s,e.r,e.q,e.p,j,j+1],3)

def Tag.down (h : Tag) (e : Regs) (j : ℕ) : Regs :=
  match h with
  | .node => ⟨j,e.p,0,0⟩
  | .unit => ⟨j,e.p,e.q,0⟩
  | .mark | .copy => ⟨j,e.p,e.q,e.r⟩

theorem Tag.map_row {ψ : ℕ → ℕ} {a d j : ℕ} (h : Tag) (e : Regs)
    (hs : Shift ψ a d) (hj : a ≤ j) : mapRow ψ (h.row e j) = h.row (e.map ψ) (j+d) := by
  have hsuc : ψ (j+1) = j+d+1 := (hs.ge _ (by omega)).trans (by omega)
  cases h with
  | node => exact mapRow_nodeRow hs hj
  | unit | mark | copy => simp [row,mapRow,Regs.map,hs.ge j hj,hsuc]

theorem Tag.map_down {ψ : ℕ → ℕ} {a d j : ℕ} (h : Tag) (e : Regs)
    (hs : Shift ψ a d) (hj : a ≤ j) : (h.down e j).map ψ = h.down (e.map ψ) (j+d) := by
  cases h <;> simp [down,Regs.map,hs.ge j hj,hs.z0]

theorem Tag.row_all {A : ℕ → Prop} (h : Tag) (e : Regs) (j : ℕ)
    (h0 : A 0) (h1 : A 1) (h2 : A 2) (he : e.All A) (hj : A j) (hn : A (j+1)) :
    ∀ v ∈ (h.row e j).1, A v := by
  rcases he with ⟨hp,hq,hr,hs⟩
  cases h <;> simp [row,nodeRow] <;> (try split) <;> simp_all

theorem Tag.down_all {A : ℕ → Prop} (h : Tag) (e : Regs) (j : ℕ)
    (h0 : A 0) (he : e.All A) (hj : A j) : (h.down e j).All A := by
  rcases he with ⟨hp,hq,hr,hs⟩
  cases h <;> simp_all [down,Regs.All]

/-- A shiftable row word with a precise interval of internal addresses. -/
structure Word where
  size : ℕ
  emit : Regs → ℕ → Pat
  len : ∀ e j, (emit e j).length = size
  map : ∀ {ψ a d}, Shift ψ a d → ∀ e j, a ≤ j →
    (emit e j).map (mapRow ψ) = emit (e.map ψ) (j+d)
  cover : ∀ {A : ℕ → Prop}, A 0 → A 1 → A 2 → ∀ e j, e.All A →
    (∀ v, j ≤ v → v ≤ j+size → A v) → ∀ row ∈ emit e j, ∀ v ∈ row.1, A v

namespace Word

def empty : Word where
  size := 0
  emit _ _ := []
  len _ _ := rfl
  map _ _ _ _ := rfl
  cover := by simp

def join (u v : Word) : Word where
  size := u.size+v.size
  emit e j := u.emit e j ++ v.emit e (j+u.size)
  len e j := by simp [u.len,v.len]
  map hs e j hj := by
    rw [List.map_append,u.map hs _ _ hj,v.map hs _ _ (by omega)]
    congr 2; omega
  cover h0 h1 h2 e j he hi r hr := by
    rcases List.mem_append.1 hr with hm | hm
    · exact u.cover h0 h1 h2 _ _ he (fun v hv hw => hi _ hv (by omega)) r hm
    · exact v.cover h0 h1 h2 _ _ he (fun v hv hw => hi _ (by omega) (by omega)) r hm

def headed (h : Tag) (k : Word) : Word where
  size := 1+k.size
  emit e j := h.row e j :: k.emit (h.down e j) (j+1)
  len e j := by simp [k.len,Nat.add_comm]
  map hs e j hj := by
    rw [List.map_cons,h.map_row e hs hj,k.map hs _ _ (by omega),h.map_down e hs hj]
    congr 2; omega
  cover h0 h1 h2 e j he hi r hr := by
    rcases List.mem_cons.1 hr with rfl | hm
    · exact h.row_all _ _ h0 h1 h2 he (hi _ le_rfl (by omega)) (hi _ (by omega) (by omega))
    · exact k.cover h0 h1 h2 _ _ (h.down_all _ _ h0 he (hi _ le_rfl (by omega)))
        (fun v hv hw => hi _ (by omega) (by omega)) r hm

def layout (u : Word) (hu : 0 < u.size) (e : Regs) (floor : ℕ) (h3 : 3 ≤ floor)
    (he : e.All (· < floor)) : Layout where
  floor := floor
  width := u.size
  pos := hu
  atRow := u.emit e
  len := fun _ _ => u.len ..
  bound j hj := u.cover (A := (· ≤ j+u.size)) (by omega) (by omega) (by omega) _ _
    (by rcases he with ⟨hp,hq,hr,hs⟩; exact ⟨by omega,by omega,by omega,by omega⟩)
    (fun _ _ h => h)
  move a j d ha hj := by
    rw [u.map (shift_sh (by omega : 3 ≤ a)) _ _ hj]
    rcases he with ⟨hp,hq,hr,hs⟩
    have eq : e.map (sh a d) = e := by
      cases e; simp_all [Regs.map,sh,show ∀ v, v < floor → v < a by omega]
    rw [eq]

end Word

def Term.word : Term z → Word
  | .nil => .empty
  | .node i k => i.word.join (.headed .node k.word)
  | .unit i l => i.word.join (.headed .unit l.word)
  | .mark l b => l.word.join (.headed .mark b.word)
  | .copy b => b.word.join (.headed .copy .empty)

def emptyRegs : Regs := ⟨0,0,0,0⟩
def Term.rows (t : Roots) := base ++ t.word.emit emptyRegs 3

theorem Term.word_size (t : Term z) : t.word.size = t.width := by
  induction t <;> simp_all [word,width,Word.join,Word.headed,Word.empty,Nat.add_assoc]

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.Word.layout
#print axioms LogicUnity.Lanes.AstraA3.Term.word_size
