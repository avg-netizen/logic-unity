import LogicUnity.Lanes.AstraA3.Placement
import LogicUnity.Lanes.AstraA3.TwoMarkers

/-! The DeepItems grammar with the two extensions of note A-R994
(`notes/drafts/I1-DEEP-REQUESTS-draft.md`), generated from `DeepItemsSyntax`.

(a) `req c i k`: a copy request of the unit frame at absolute level `c` (0 is the
outermost unit), hung at the enclosing row, with the Items list `k` under it.
(b) The list under a copy head is an Items list: units are allowed there.

Frames are numbered by absolute level. A move that materializes the captured list of
frame `c` at stack depth `d` raises every request level `≥ c` inside the copy by `d-c`
(`Term.lift`). The material is an ordinary node when the captured owner row is
ordinary and a request when it is in request form (`Term.X`).

The foreign atom `omega` of DeepItems is not carried over (its relocation lemmas are
stated for ordinary owners only); `om` and `kf` are. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw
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
abbrev Roots := Term .roots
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

def width : Term z → ℕ
  | .nil => 0
  | .node i k => i.width + 1 + k.width
  | .unit i l => i.width + 1 + l.width
  | .mark l b => l.width + 1 + b.width
  | .copy b k => b.width + 1 + k.width
  | .req _ i k => i.width + 1 + k.width
  | .om i => i.width + 3
  | .kf => 2
  | .donors n => 2*(n+2)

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

@[simp] theorem lift_zero (a : ℕ) (t : Term z) : t.lift a 0 = t := by
  induction t <;> simp_all [lift]

@[simp] theorem width_lift (a δ : ℕ) (t : Term z) : (t.lift a δ).width = t.width := by
  induction t <;> simp_all [lift,width]

/-- The material of a captured owner hung after the siblings `i`. In the zones without
units (`roots`, `kids`) no frame exists; the value there is irrelevant. -/
def X : {z : Zone} → Form → Term z → Items → Term z
  | _, some c, i, k => .req c i k
  | .items, none, i, k => .node i k
  | .forest, none, i, k => .node i k
  | .body, none, i, k => .node i k
  | .roots, none, i, _ => i
  | .kids, none, i, _ => i

/-- Scoping. `A` is the set of frame levels a request may name at this position and `n`
the number of enclosing unit frames. A forest does not admit its own frame: a node
or request in a forest hangs under the unit row itself, so the copy rule would
redirect that frame's cut. Marker bodies admit it. -/
def Ok : Term z → (ℕ → Prop) → ℕ → Prop
  | .nil, _, _ => True
  | .node i k, A, n => i.Ok A n ∧ k.Ok A n
  | .unit i l, A, n => i.Ok A n ∧ l.Ok A (n+1)
  | .mark l b, A, n => l.Ok A n ∧ b.Ok (fun r => A r ∨ r+1 = n) n
  | .copy b k, A, n => b.Ok A n ∧ k.Ok A n
  | .req c i k, A, n => A c ∧ i.Ok A n ∧ k.Ok A n
  | .om i, A, n => i.Ok A n
  | .kf, _, _ => True
  | .donors _, _, _ => True

theorem Ok.mono {t : Term z} {A B : ℕ → Prop} {n : ℕ} (h : t.Ok A n) (hAB : ∀ r, A r → B r) :
    t.Ok B n := by
  induction t generalizing A B n with
  | nil | kf | donors => trivial
  | node i k hi hk => exact ⟨hi h.1 hAB,hk h.2 hAB⟩
  | unit i l hi hl => exact ⟨hi h.1 hAB,hl h.2 hAB⟩
  | mark l b hl hb => exact ⟨hl h.1 hAB,hb h.2 (fun r hr => hr.imp (hAB r) id)⟩
  | copy b k hb hk => exact ⟨hb h.1 hAB,hk h.2 hAB⟩
  | req c i k hi hk => exact ⟨hAB _ h.1,hi h.2.1 hAB,hk h.2.2 hAB⟩
  | om i hi => exact hi h hAB

def rep (h : Term z → Term z) (n : ℕ) (i : Term z) := h^[n] i

theorem rep_zero (h : Term z → Term z) (i : Term z) : rep h 0 i = i := rfl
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

/-- Every scoped term is empty, a successor leaf, has a move, or has a limit. -/
theorem classify (t : Term z) {fs : List Cap} {own : Form} {A : ℕ → Prop}
    (ht : t.Ok A fs.length) (hA : ∀ r, A r → r < fs.length)
    (hne : z = .forest ∨ z = .body → fs ≠ []) :
    t = .nil ∨ (∃ i, t = .node i .nil) ∨ (∃ u, Move fs own t u) ∨ ∃ f, Lim t f := by
  induction t generalizing fs own A with
  | nil => exact Or.inl rfl
  | @node z i k _ ih =>
    rcases ih (own := none) ht.2 hA (fun h => (under_inner z h).elim) with
      hk | ⟨k',hk⟩ | ⟨u,hu⟩ | ⟨f,hf⟩
    · subst k; exact Or.inr (.inl ⟨i,rfl⟩)
    · subst k; exact Or.inr (.inr (.inr ⟨_,.nodeLeaf _ _⟩))
    · exact Or.inr (.inr (.inl ⟨_,.node hu⟩))
    · exact Or.inr (.inr (.inr ⟨_,.node hf⟩))
  | @req z c i k _ ih =>
    rcases ih (own := some c) ht.2.2 hA (by simp) with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst k; exact Or.inr (.inr (.inl ⟨_,.reqLeaf (hA _ ht.1)⟩))
    · subst k; exact Or.inr (.inr (.inr ⟨_,.reqLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.req h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.req h⟩))
  | unit i l _ ih =>
    have hA' : ∀ r, A r → r < (fs ++ [(⟨own,i⟩ : Cap)]).length := fun r hr => by
      have := hA r hr; simp; omega
    have hl : l.Ok A (fs ++ [(⟨own,i⟩ : Cap)]).length := by simpa using ht.2
    rcases ih (own := own) hl hA' (by simp) with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst l; exact Or.inr (.inr (.inl ⟨_,.unit0⟩))
    · subst l; exact Or.inr (.inr (.inr ⟨_,.unitLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.unit h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.unit h⟩))
  | mark l b _ ih =>
    have ne := hne (.inl rfl)
    have hA' : ∀ r, (A r ∨ r+1 = fs.length) → r < fs.length := fun r hr => by
      rcases hr with hr | hr
      · exact hA r hr
      · omega
    rcases ih (own := own) ht.2 hA' (fun _ => ne) with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst b
      obtain ⟨gs,F,rfl⟩ := (List.eq_nil_or_concat fs).resolve_left ne
      rw [List.concat_eq_append]; exact Or.inr (.inr (.inl ⟨_,.mark0⟩))
    · subst b; exact Or.inr (.inr (.inr ⟨_,.markLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.mark h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.mark h⟩))
  | copy b k _ ih =>
    have ne := hne (.inr rfl)
    rcases ih (own := some (fs.length-1)) ht.2 hA (by simp) with h | ⟨j,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · subst k
      obtain ⟨gs,F,rfl⟩ := (List.eq_nil_or_concat fs).resolve_left ne
      rw [List.concat_eq_append]; exact Or.inr (.inr (.inl ⟨_,.copy⟩))
    · subst k; exact Or.inr (.inr (.inr ⟨_,.copyLeaf ..⟩))
    · exact Or.inr (.inr (.inl ⟨_,.deep h⟩))
    · exact Or.inr (.inr (.inr ⟨_,.deep h⟩))
  | om i _ => exact Or.inr (.inr (.inl ⟨_,.om⟩))
  | kf =>
    obtain ⟨gs,F,rfl⟩ := (List.eq_nil_or_concat fs).resolve_left (hne (.inl rfl))
    rw [List.concat_eq_append]; exact Or.inr (.inr (.inl ⟨_,.kf⟩))

  | donors n => exact Or.inr (.inr (.inl ⟨_,.donors n⟩))

theorem Move.nonempty {fs : List Cap} {own : Form} {t u : Term z} (h : Move fs own t u) :
    t ≠ .nil := by cases h <;> simp

end Term
end LogicUnity.CrossRepo.DotConeForest


/-! Literal row compilation for the request grammar. Emission carries, besides the
registers of `AstraA3.Word`, the stack of unit frames (owner parent, owner index, cut)
that a request row reads. Generated from `DeepItemsEncoding`. -/
namespace LogicUnity.CrossRepo.DotConeForest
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

def donorWord : ℕ → FWord
  | 0 => .empty
  | 1 => .headed .mark (.headed .unit .empty)
  | n+2 => (donorWord (n+1)).join (.headed .mark (.headed .unit .empty))

theorem donorWord_succ (n : ℕ) :
    donorWord (n+1)=(donorWord n).join (.headed .mark (.headed .unit .empty)) := by
  cases n <;> rfl

theorem donorWord_stack (n : ℕ) (e : Regs) (s t : List Fr) (j : ℕ) :
    (donorWord n).emit e s j = (donorWord n).emit e t j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [donorWord_succ]
    simp only [join,ih,headed,empty,Head.row]

theorem donorWord_size (n : ℕ) : (donorWord n).size=2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [donorWord_succ]
    simp only [join,headed,empty,ih]
    omega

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
  | .donors n => FWord.donorWord (n+2)

def rows (t : Roots) := base ++ t.word.emit emptyRegs [] 3

theorem word_size (t : Term z) : t.word.size = t.width := by
  induction t <;> simp_all [word,width,FWord.join,FWord.headed,FWord.empty,Nat.add_assoc,FWord.donorWord_size]

theorem word_pending (n : ℕ) : (pending n).word=FWord.donorWord n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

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

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.word_size
#print axioms LogicUnity.CrossRepo.DotConeForest.FWord.layout
