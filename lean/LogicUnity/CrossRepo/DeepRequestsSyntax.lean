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
namespace LogicUnity.CrossRepo.DeepRequests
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
  deriving Repr

abbrev Items := Term .items
abbrev Roots := Term .roots
abbrev Forest := Term .forest
abbrev Body := Term .body

/-- The owner form of an Items list: `none` for an ordinary node row, `some c` for a
row in request form with cap `c` (a request, or a copy head with `c` its innermost
frame). -/
abbrev Form := Option ℕ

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

theorem Ok.mono {t : Term z} {A B : ℕ → Prop} {n : ℕ} (h : t.Ok A n) (hAB : ∀ r, A r → B r) :
    t.Ok B n := by
  induction t generalizing A B n with
  | nil | kf => trivial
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

theorem Move.nonempty {fs : List Cap} {own : Form} {t u : Term z} (h : Move fs own t u) :
    t ≠ .nil := by cases h <;> simp

end Term
end LogicUnity.CrossRepo.DeepRequests
