import LogicUnity.CrossRepo.DeepItemsPair
import LogicUnity.CrossRepo.DotConeDonorStep
import LogicUnity.CrossRepo.DotConeForestSyntax
import LogicUnity.TrackA.RawMarkerM

/-! Emission of a lifted list. A list captured at stack depth `a` and materialized at
depth `a+δ` is emitted, after raising its own request levels by `δ`, as the original
list was: requests to outer frames read the same frames, requests to its own inner
frames read the relocated ones. With `δ = 0` this is the statement that emission reads
only the frames a scoped list may name. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

theorem look_append_left {st : List Fr} (f : List Fr) {r : ℕ} (h : r < st.length) :
    look (st ++ f) r = look st r := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem look_append_right (st : List Fr) (f : List Fr) (r : ℕ) :
    look (st ++ f) (st.length + r) = look f r := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem look_concat (st : List Fr) (f : Fr) : look (st ++ [f]) st.length = f := by
  simpa [look] using look_append_right st [f] 0

/-- The comparison of a stack `st` (depth of the original) with a stack `st'`. -/
structure Rel (a δ : ℕ) (A : ℕ → Prop) (st st' : List Fr) : Prop where
  am : a ≤ st.length
  len : st'.length = st.length + δ
  inA : ∀ r, A r → r < st.length
  outer : ∀ r, A r → r < a → look st' r = look st r
  inner : ∀ r, a ≤ r → r < st.length → look st' (r+δ) = look st r

namespace Rel
variable {a δ : ℕ} {A : ℕ → Prop} {st st' : List Fr}

theorem push (h : Rel a δ A st st') (f : Fr) : Rel a δ A (st ++ [f]) (st' ++ [f]) where
  am := by have := h.am; simp; omega
  len := by simp [h.len]; omega
  inA r hr := by have := h.inA r hr; simp; omega
  outer r hr hra := by
    rw [look_append_left _ (h.inA r hr),look_append_left _ (by have := h.inA r hr; rw [h.len]; omega)]
    exact h.outer r hr hra
  inner r har hr := by
    simp only [List.length_append,List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · rw [look_append_left _ hr,look_append_left _ (by rw [h.len]; omega)]
      exact h.inner r har hr
    · rw [look_concat,show st.length+δ = st'.length by rw [h.len],look_concat]

theorem top (h : Rel a δ A st st') (ha : a < st.length) :
    Rel a δ (fun r => A r ∨ r+1 = st.length) st st' where
  am := h.am
  len := h.len
  inA r hr := by rcases hr with hr | hr; exact h.inA r hr; omega
  outer r hr hra := by rcases hr with hr | hr; exact h.outer r hr hra; omega
  inner := h.inner

end Rel

theorem Term.emit_lift (t : Term z) {a δ : ℕ} {A : ℕ → Prop} {st st' : List Fr}
    (ht : t.Ok A st.length) (h : Rel a δ A st st') (hz : z = .forest ∨ z = .body → a < st.length)
    (e : Regs) (j : ℕ) : (t.lift a δ).word.emit e st' j = t.word.emit e st j := by
  induction t generalizing A st st' e j with
  | nil => rfl
  | @node z i k hi hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht.1 h hz,hk ht.2 h (fun hz' => (under_inner z hz').elim)]
  | unit i l hi hl =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    have hl' : l.Ok A (st ++ [(⟨e.q,e.p,j+i.width⟩ : Fr)]).length := by simpa using ht.2
    rw [hi ht.1 h (by simp),hl hl' (h.push _) (fun _ => by have := h.am; simp; omega)]
  | mark l b hl hb =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    have ha := hz (.inl rfl)
    rw [hl ht.1 h hz,hb ht.2 (h.top ha) (fun _ => ha)]
  | copy b k hb hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hb ht.1 h hz,hk ht.2 h (by simp)]
  | @req z c i k hi hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht.2.1 h hz,hk ht.2.2 h (by simp)]
    have hc : look st' (if c < a then c else c+δ) = look st c := by
      split
      · exact h.outer c ht.1 (by assumption)
      · exact h.inner c (by omega) (h.inA c ht.1)
    rw [hc]
    rfl
  | om i hi =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht h hz]
    rfl
  | kf => rfl
  | donors n => exact FWord.donorWord_stack (n+2) e st' st j

/-- Emission of a scoped list reads only the frames it may name. -/
theorem Term.emit_congr (t : Term z) (hz : z = .items) {A : ℕ → Prop} {st st' : List Fr}
    (ht : t.Ok A st.length) (hA : ∀ r, A r → r < st.length) (hlen : st'.length = st.length)
    (hag : ∀ r, A r → look st' r = look st r) (e : Regs) (j : ℕ) :
    t.word.emit e st' j = t.word.emit e st j := by
  have h : Rel st.length 0 A st st' :=
    ⟨le_rfl,by simp [hlen],hA,fun r hr _ => hag r hr,fun r h1 h2 => by omega⟩
  have := t.emit_lift ht h (fun h' => by subst hz; rcases h' with h' | h' <;> cases h') e j
  simpa using this

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.emit_lift


/-! Placement invariants for the request grammar.

`Zoned z c` is the structural shape of a cursor (what stability needs). `Placed z fs own A c`
adds the captured frames: for every frame level an owner whose list is already on the
tape, with the frame triple on the stack, and the scoping facts that make a later copy
of that list fix every frame its requests name. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

/-- The row of an owner form hung under `p` at index `j`. -/
def formRow (f : Form) (st : List Fr) (p j : ℕ) : Row × ℕ :=
  match f with
  | none => nodeRow p j
  | some c => reqRow (look st c) p j

namespace Owner

theorem row_eq (o : Owner) : o.row = formRow o.form o.st o.parent o.idx := by
  unfold row formRow; cases o.form <;> rfl

def cut (o : Owner) (i : Items) := o.cursor.addr i.word

theorem cut_eq (o : Owner) (i : Items) : o.cut i = o.idx+1+i.word.size := by
  rw [cut,Cursor.addr,o.start]

theorem lt_cut (o : Owner) (i : Items) : o.idx < o.cut i := by rw [o.cut_eq]; omega

/-- The frame opened by a unit over the list `i`. -/
def frame (o : Owner) (i : Items) : Fr := ⟨o.parent,o.idx,o.cut i⟩

theorem enter_unit_st (o : Owner) (i : Items) :
    (o.cursor.enter .unit i.word).st = o.st ++ [o.frame i] := rfl

theorem enter_unit_e (o : Owner) (i : Items) :
    (o.cursor.enter .unit i.word).e = ⟨o.cut i,o.idx,o.parent,0⟩ := rfl

/-- A frame level the list may name: it exists and lies below the owner's parent. -/
def Good (o : Owner) (r : ℕ) : Prop := r < o.st.length ∧ (look o.st r).All (· < o.parent)

/-- The list `s` under `o` may be captured: it is scoped by `B`, and every level of `B`
and the cap of the owner row are good. -/
structure Capt (o : Owner) (s : Items) (B : ℕ → Prop) : Prop where
  ok : s.Ok B o.st.length
  good : ∀ r, B r → o.Good r
  form : ∀ c, o.form = some c → o.Good c

end Owner

namespace Cursor

theorem front_prefix (c : Cursor) (h : Head) (w : FWord) : c.front <+: (c.enter h w).front := by
  rw [enter_front]
  exact ⟨w.emit c.e c.st c.start ++ [h.row c.e c.st (c.addr w)],by simp [front,extra,List.append_assoc]⟩

theorem read_head_prefix (c : Cursor) (h : Head) (t : Term z) :
    c.read t <+: (c.enter h t.word).front := by
  rw [enter_front]; exact ⟨_,rfl⟩

theorem front_read (c : Cursor) (t : Term z) : c.front <+: c.read t := by
  rw [read_eq]; exact List.prefix_append _ _

end Cursor

/-- The structural shape of a cursor in each zone. -/
structure Zoned (z : Zone) (c : Cursor) : Prop where
  bound : c.Bounded
  below : ∀ f ∈ c.st, f.All (· ≤ c.e.p)
  parent : z ≠ .roots → 3 ≤ c.e.p
  top : z = .roots ∨ z = .kids → c.st = []
  owner : z = .items → ∃ o : Owner, c = o.cursor
  forest : z = .forest → ∃ (o : Owner) (s : Items), c = o.cursor.enter .unit s.word
  body : z = .body → ∃ (o : Owner) (s : Items) (l : Forest),
    c = (o.cursor.enter .unit s.word).enter .mark l.word

/-- The owner placed by a head over the siblings `w`. -/
def Cursor.owner (c : Cursor) (w : FWord) (f : Form) (hp : 3 ≤ c.e.p) (hb : c.Bounded)
    (hbe : ∀ g ∈ c.st, g.All (· ≤ c.e.p)) : Owner :=
  ⟨c.extra w,c.e.p,c.st,f,hp,by rw [c.length_extra]; exact hb.1.1.trans_le (c.addr_ge w),hbe⟩

theorem Cursor.owner_idx (c : Cursor) (w : FWord) (f : Form) (hp hb hbe) :
    (c.owner w f hp hb hbe).idx = c.addr w := c.length_extra w

theorem Cursor.owner_cursor (c : Cursor) (w : FWord) (f : Form) (hp hb hbe)
    (hrow : formRow f c.st c.e.p (c.addr w) = (match f with
      | none => Head.node | some r => Head.req r).row c.e c.st (c.addr w)) :
    (c.owner w f hp hb hbe).cursor = c.enter (match f with
      | none => Head.node | some r => Head.req r) w := by
  have e := c.owner_idx w f hp hb hbe
  unfold Owner.cursor Cursor.enter
  rw [Owner.row_eq,e]
  cases f <;> simp_all [Cursor.owner,Head.down,Head.push,formRow,Head.row]

namespace Zoned

theorem root : Zoned .roots Cursor.root :=
  ⟨⟨by simp [Regs.All,Cursor.root,emptyRegs,Cursor.start,Cursor.front,base],by simp [Cursor.root]⟩,
    by simp [Cursor.root],by simp,fun _ => rfl,by simp,by simp,by simp⟩

theorem lt_start {c : Cursor} (hc : Zoned z c) : c.e.p < c.start := hc.bound.1.1

/-- Children of an ordinary node. -/
theorem node {c : Cursor} (hc : Zoned z c) (i : Term z) : Zoned z.under (c.enter .node i.word) := by
  have hg := c.start_ge.trans (c.addr_ge i.word)
  have hlt := hc.lt_start.trans_le (c.addr_ge i.word)
  refine ⟨c.bounded_enter _ _ hc.bound,?_,fun _ => hg,?_,?_,?_,?_⟩
  · intro f hf
    obtain ⟨x,y,w⟩ := hc.below f hf
    exact ⟨by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega⟩
  · intro hz
    change c.st = []
    cases z <;> simp_all [Zone.under]
    exact hc.top (.inl rfl)
  · intro hz
    have hnr : z ≠ .roots := by rintro rfl; simp [Zone.under] at hz
    refine ⟨c.owner i.word none (hc.parent hnr) hc.bound hc.below,?_⟩
    rw [c.owner_cursor i.word none _ _ _ (by rfl)]
  · cases z <;> simp [Zone.under]
  · cases z <;> simp [Zone.under]

/-- Children of a request. -/
theorem req {c : Cursor} (hc : Zoned z c) (hz : z ≠ .roots) (r : ℕ) (i : Term z) :
    Zoned .items (c.enter (.req r) i.word) := by
  have hg := c.start_ge.trans (c.addr_ge i.word)
  have hlt := hc.lt_start.trans_le (c.addr_ge i.word)
  refine ⟨c.bounded_enter _ _ hc.bound,?_,fun _ => hg,by simp,?_,by simp,by simp⟩
  · intro f hf
    obtain ⟨x,y,w⟩ := hc.below f hf
    exact ⟨by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega⟩
  · intro _
    refine ⟨c.owner i.word (some r) (hc.parent hz) hc.bound hc.below,?_⟩
    rw [c.owner_cursor i.word (some r) _ _ _ (by rfl)]

theorem unit {c : Cursor} (hc : Zoned .items c) (i : Items) : Zoned .forest (c.enter .unit i.word) := by
  obtain ⟨o,rfl⟩ := hc.owner rfl
  have hlt := o.lt_cut i
  have hpi : o.parent < o.idx := o.lt
  refine ⟨o.cursor.bounded_enter _ _ hc.bound,?_,fun _ => ?_,by simp,by simp,fun _ => ⟨o,i,rfl⟩,by simp⟩
  · rw [o.enter_unit_st,o.enter_unit_e]
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨x,y,w⟩ := o.below f hf
      exact ⟨by change _ ≤ o.cut i; omega,by change _ ≤ o.cut i; omega,by change _ ≤ o.cut i; omega⟩
    · obtain rfl := List.mem_singleton.1 hf
      exact ⟨by change o.parent ≤ o.cut i; omega,by change o.idx ≤ o.cut i; omega,le_refl _⟩
  · rw [o.enter_unit_e]; change 3 ≤ o.cut i; have := o.ge; omega

theorem mark {c : Cursor} (hc : Zoned .forest c) (l : Forest) : Zoned .body (c.enter .mark l.word) := by
  obtain ⟨o,s,rfl⟩ := hc.forest rfl
  have hg := (o.cursor.enter .unit s.word).start_ge.trans ((o.cursor.enter .unit s.word).addr_ge l.word)
  have hlt := hc.lt_start.trans_le ((o.cursor.enter .unit s.word).addr_ge l.word)
  refine ⟨Cursor.bounded_enter _ _ _ hc.bound,?_,fun _ => hg,by simp,by simp,by simp,
    fun _ => ⟨o,s,l,rfl⟩⟩
  intro f hf
  obtain ⟨x,y,w⟩ := hc.below f hf
  exact ⟨by change _ ≤ Cursor.addr _ _; omega,by change _ ≤ Cursor.addr _ _; omega,
    by change _ ≤ Cursor.addr _ _; omega⟩

/-- In a marker body, the copy head row is the request row of the innermost frame. -/
theorem copy_row {c : Cursor} (hc : Zoned .body c) (j : ℕ) :
    Head.copy.row c.e c.st j = reqRow (look c.st (c.st.length-1)) c.e.p j := by
  obtain ⟨o,s,l,rfl⟩ := hc.body rfl
  have hs : ((o.cursor.enter .unit s.word).enter .mark l.word).st = o.st ++ [o.frame s] := rfl
  rw [hs,show (o.st ++ [o.frame s]).length - 1 = o.st.length by simp,look_concat]
  rfl

theorem body_top {c : Cursor} (hc : Zoned .body c) :
    c.st.length - 1 < c.st.length ∧ (look c.st (c.st.length-1)).All (· < c.e.p) := by
  obtain ⟨o,s,l,rfl⟩ := hc.body rfl
  have hs : ((o.cursor.enter .unit s.word).enter .mark l.word).st = o.st ++ [o.frame s] := rfl
  have he : ((o.cursor.enter .unit s.word).enter .mark l.word).e.p =
      (o.cursor.enter .unit s.word).addr l.word := rfl
  have hst := (o.cursor.enter .unit s.word).addr_ge l.word
  rw [Cursor.enter_start] at hst
  rw [hs,he,show (o.st ++ [o.frame s]).length - 1 = o.st.length by simp,look_concat]
  have := o.lt_cut s
  have hpi : o.parent < o.idx := o.lt
  unfold Owner.cut at *
  refine ⟨by simp,?_,?_,?_⟩ <;> simp only [Owner.frame,Owner.cut] <;> omega

theorem copy {c : Cursor} (hc : Zoned .body c) (b : Body) : Zoned .items (c.enter .copy b.word) := by
  have hg := c.start_ge.trans (c.addr_ge b.word)
  have hlt := hc.lt_start.trans_le (c.addr_ge b.word)
  refine ⟨c.bounded_enter _ _ hc.bound,?_,fun _ => hg,by simp,?_,by simp,by simp⟩
  · intro f hf
    obtain ⟨x,y,w⟩ := hc.below f hf
    exact ⟨by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega,by change _ ≤ c.addr _; omega⟩
  · intro _
    refine ⟨c.owner b.word (some (c.st.length-1)) (hc.parent (by simp)) hc.bound hc.below,?_⟩
    rw [c.owner_cursor b.word (some (c.st.length-1)) _ _ _ (by rfl)]
    unfold Cursor.enter
    rw [hc.copy_row]
    rfl

end Zoned

/-- A captured frame at level `r`: an owner whose list is on the tape before `P`. -/
def FrameAt (st : List Fr) (P : Pat) (F : Cap) (r : ℕ) : Prop :=
  ∃ (o : Owner) (B : ℕ → Prop), o.form = F.form ∧ o.st = st.take r ∧ look st r = o.frame F.list ∧
    o.cursor.read F.list <+: P ∧ o.Capt F.list B

theorem FrameAt.mono {st st' : List Fr} {P P' : Pat} {F : Cap} {r : ℕ} (h : FrameAt st P F r)
    (hst : st' = st ++ X) (hr : r < st.length) (hP : P <+: P') : FrameAt st' P' F r := by
  obtain ⟨o,B,h1,h2,h3,h4,h5⟩ := h
  subst hst
  exact ⟨o,B,h1,by rw [h2,List.take_append_of_le_length hr.le],by rw [look_append_left _ hr,h3],
    h4.trans hP,h5⟩

structure Placed (z : Zone) (fs : List Cap) (own : Form) (A : ℕ → Prop) (c : Cursor) : Prop where
  zoned : Zoned z c
  len : c.st.length = fs.length
  frames : ∀ r (h : r < fs.length), FrameAt c.st c.front (fs[r]'h) r
  chain : ∀ r, A r → r < fs.length ∧ (look c.st r).All (· < c.e.p)
  items : z = .items → ∃ o : Owner, c = o.cursor ∧ o.form = own ∧ (∀ r, A r → o.Good r) ∧
    (∀ x, own = some x → o.Good x)
  forest : z = .forest → ∃ (gs : List Cap) (F : Cap) (o : Owner) (B : ℕ → Prop), fs = gs ++ [F] ∧
    c = o.cursor.enter .unit F.list.word ∧ o.form = F.form ∧ o.Capt F.list B
  body : z = .body → ∃ (gs : List Cap) (F : Cap) (o : Owner) (l : Forest) (B : ℕ → Prop),
    fs = gs ++ [F] ∧ c = (o.cursor.enter .unit F.list.word).enter .mark l.word ∧ o.form = F.form ∧
    o.Capt F.list B

namespace Placed
variable {fs : List Cap} {own : Form} {A : ℕ → Prop} {c : Cursor}

theorem root : Placed .roots [] none (fun _ => False) Cursor.root :=
  ⟨Zoned.root,rfl,fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩

theorem frames_enter (hc : Placed z fs own A c) (h : Head) (w : FWord) (hst : (c.enter h w).st = c.st) :
    ∀ r (hr : r < fs.length), FrameAt (c.enter h w).st (c.enter h w).front (fs[r]'hr) r := by
  intro r hr
  rw [hst]
  exact (hc.frames r hr).mono (X := []) (by simp) (by rw [hc.len]; exact hr) (c.front_prefix h w)

theorem chain_enter (hc : Placed z fs own A c) (h : Head) (w : FWord)
    (hst : (c.enter h w).st = c.st) (hp : c.addr w ≤ (c.enter h w).e.p) :
    ∀ r, A r → r < fs.length ∧ (look (c.enter h w).st r).All (· < (c.enter h w).e.p) := by
  intro r hr
  obtain ⟨h1,x,y,z⟩ := hc.chain r hr
  have := hc.zoned.lt_start.trans_le (c.addr_ge w)
  rw [hst]
  exact ⟨h1,by omega,by omega,by omega⟩

/-- Children of an ordinary node. -/
theorem node (hc : Placed z fs own A c) (i : Term z) :
    Placed z.under fs none A (c.enter .node i.word) := by
  refine ⟨hc.zoned.node i,hc.len,hc.frames_enter _ _ rfl,hc.chain_enter _ _ rfl le_rfl,?_,?_,?_⟩
  · intro hz
    have hnr : z ≠ .roots := by rintro rfl; simp [Zone.under] at hz
    let o := c.owner i.word none (hc.zoned.parent hnr) hc.zoned.bound hc.zoned.below
    refine ⟨o,(c.owner_cursor i.word none _ _ _ rfl).symm,rfl,fun r hr => ?_,by simp⟩
    obtain ⟨h1,x,y,w⟩ := hc.chain r hr
    exact ⟨by change r < c.st.length; rw [hc.len]; exact h1,x,y,w⟩
  · intro hz; exact (Term.under_inner z (.inl hz)).elim
  · intro hz; exact (Term.under_inner z (.inr hz)).elim

/-- Children of a request. -/
theorem req (hc : Placed z fs own A c) (hz : z ≠ .roots) {r : ℕ} (hr : A r) (i : Term z) :
    Placed .items fs (some r) A (c.enter (.req r) i.word) := by
  refine ⟨hc.zoned.req hz r i,hc.len,hc.frames_enter _ _ rfl,hc.chain_enter _ _ rfl le_rfl,?_,by simp,by simp⟩
  intro _
  let o := c.owner i.word (some r) (hc.zoned.parent hz) hc.zoned.bound hc.zoned.below
  have good : ∀ x, A x → o.Good x := fun x hx => by
    obtain ⟨h1,a,b,d⟩ := hc.chain x hx
    exact ⟨by change x < c.st.length; rw [hc.len]; exact h1,a,b,d⟩
  exact ⟨o,(c.owner_cursor i.word (some r) _ _ _ rfl).symm,rfl,good,fun x hx => by
    cases hx; exact good _ hr⟩

/-- The list under a copy head names the innermost frame. -/
theorem copy (hc : Placed .body fs own A c) (b : Body) :
    Placed .items fs (some (fs.length-1)) A (c.enter .copy b.word) := by
  refine ⟨hc.zoned.copy b,hc.len,hc.frames_enter _ _ rfl,hc.chain_enter _ _ rfl le_rfl,?_,by simp,by simp⟩
  intro _
  let o := c.owner b.word (some (c.st.length-1)) (hc.zoned.parent (by simp)) hc.zoned.bound
    hc.zoned.below
  have good : ∀ x, A x → o.Good x := fun x hx => by
    obtain ⟨h1,a,b,d⟩ := hc.chain x hx
    exact ⟨by change x < c.st.length; rw [hc.len]; exact h1,a,b,d⟩
  have cur : o.cursor = c.enter .copy b.word := by
    rw [c.owner_cursor b.word _ _ _ _ rfl]
    unfold Cursor.enter
    rw [hc.zoned.copy_row]
    rfl
  refine ⟨o,cur.symm,by show some (c.st.length - 1) = _; rw [hc.len],good,fun x hx => ?_⟩
  cases hx
  obtain ⟨h1,h2⟩ := hc.zoned.body_top
  rw [← hc.len]
  exact ⟨h1,h2⟩


/-- A unit opens a frame over its siblings. -/
theorem unit (hc : Placed .items fs own A c) (i : Items) (hi : i.Ok A fs.length) :
    Placed .forest (fs ++ [⟨own,i⟩]) own A (c.enter .unit i.word) := by
  obtain ⟨o,rfl,hform,hgood,hown⟩ := hc.items rfl
  have hlen : o.st.length = fs.length := hc.len
  have hst : (o.cursor.enter .unit i.word).st = o.st ++ [o.frame i] := rfl
  have hpi : o.parent < o.idx := o.lt
  have hcut := o.lt_cut i
  have capt : o.Capt i A := ⟨by rw [hlen]; exact hi,hgood,fun x hx => hown x (hform ▸ hx)⟩
  refine ⟨hc.zoned.unit i,by rw [hst]; simp [hlen],?_,?_,by simp,
    fun _ => ⟨fs,⟨own,i⟩,o,A,rfl,rfl,hform,capt⟩,by simp⟩
  · intro r hr
    by_cases h : r < fs.length
    · rw [List.getElem_append_left h]
      exact (hc.frames r h).mono hst (by rw [← hlen] at h; exact h) (o.cursor.front_prefix _ _)
    · have e : r = fs.length := by simp at hr; omega
      subst e
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      refine ⟨o,A,hform,?_,?_,o.cursor.read_head_prefix .unit i,capt⟩
      · rw [hst,← hlen,List.take_left']; rfl
      · rw [hst,← hlen,look_concat]
  · intro r hr
    obtain ⟨h1,x,y,w⟩ := hgood r hr
    rw [hst,look_append_left _ h1,o.enter_unit_e]
    refine ⟨by simp; omega,?_,?_,?_⟩ <;> (change _ < o.cut i; omega)

/-- A marker body admits the innermost frame. -/
theorem mark (hc : Placed .forest fs own A c) (l : Forest) :
    Placed .body fs own (fun r => A r ∨ r+1 = fs.length) (c.enter .mark l.word) := by
  obtain ⟨gs,F,o,B,hfs,rfl,hform,hcapt⟩ := hc.forest rfl
  have hz := hc.zoned.mark l
  refine ⟨hz,hc.len,hc.frames_enter _ _ rfl,?_,by simp,by simp,
    fun _ => ⟨gs,F,o,l,B,hfs,rfl,hform,hcapt⟩⟩
  intro r hr
  rcases hr with hr | hr
  · exact hc.chain_enter _ _ rfl le_rfl r hr
  · obtain ⟨h1,h2⟩ := hz.body_top
    have e : r = (Cursor.enter (o.cursor.enter .unit F.list.word) .mark l.word).st.length - 1 := by
      change r = (o.cursor.enter .unit F.list.word).st.length - 1
      rw [hc.len]; omega
    rw [e]
    exact ⟨by rw [← e]; omega,h2⟩

end Placed

end LogicUnity.CrossRepo.DotConeForest


/-! Stability of every encoded term (generated from `DeepItemsStability`). The only
suitable rows are root nodes and markers; a request row, like a copy head, has even
length. Stability needs no owners, only the shape of a forest cursor. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

/-- A forest cursor sits right after its unit row. -/
structure Shaped (z : Zone) (c : Cursor) : Prop where
  bound : c.Bounded
  forest : z = .forest → c.e.q < c.e.p ∧
    ∃ P : Pat, c.front = P ++ [([c.e.r,c.e.q,c.e.p,c.e.p+1],1)] ∧ P.length+1 = c.e.p

namespace Shaped

theorem enter {c : Cursor} (hc : c.Bounded) (h : Head) (w : FWord) (hz : z ≠ .forest) :
    Shaped z (c.enter h w) := ⟨c.bounded_enter _ _ hc,fun e => (hz e).elim⟩

theorem unit {c : Cursor} (hc : c.Bounded) (w : FWord) : Shaped .forest (c.enter .unit w) := by
  refine ⟨c.bounded_enter _ _ hc,fun _ => ⟨?_,base ++ c.extra w,?_,?_⟩⟩
  · exact hc.1.1.trans_le (c.addr_ge w)
  · rw [Cursor.enter_front]; rfl
  · exact c.length_extra w

theorem of_zoned {c : Cursor} (hc : Zoned z c) : Shaped z c := by
  refine ⟨hc.bound,fun hz => ?_⟩
  obtain ⟨o,s,rfl⟩ := hc.forest hz
  exact ⟨o.lt_cut s,base ++ o.cursor.extra s.word,by rw [Cursor.enter_front]; rfl,
    o.cursor.length_extra _⟩

end Shaped

private theorem stable_cons_end {p : Pat} {r : Row × ℕ} (hp : Stable p)
    (h : ∀ rest, Triv ((p ++ [r]) ++ rest) r) : Stable (p ++ [r]) := by
  intro tail z hz hs
  rcases List.mem_append.1 hz with hm | hm
  · rw [List.append_assoc]; exact hp _ _ hm hs
  · obtain rfl := List.mem_singleton.1 hm; exact h _

theorem stable_enter_node {c : Cursor} {i : Term z} (hi : Stable (c.read i)) :
    Stable (c.enter .node i.word).front := by
  rw [Cursor.enter_front]
  by_cases hp : c.e.p = 0
  · apply stable_cons_end hi
    intro rest
    simp only [Head.row,hp]
    apply triv_root
    simpa only [Cursor.read,List.append_assoc] using
      getD_one_base (c.extra i.word ++ [nodeRow 0 (c.addr i.word)] ++ rest)
  · exact stable_append_unsuitable hi (by simp [Head.row,nodeRow,hp,suitable])

theorem stable_enter_even {c : Cursor} {t : Term z} (hi : Stable (c.read t)) {h : Head}
    (hh : h = .unit ∨ h = .copy ∨ ∃ r, h = .req r) : Stable (c.enter h t.word).front := by
  rw [Cursor.enter_front]
  apply stable_append_unsuitable hi
  rcases hh with rfl | rfl | ⟨r,rfl⟩ <;> simp [Head.row,reqRow,suitable]

theorem stable_enter_mark {c : Cursor} {l : Forest} (hc : Shaped .forest c)
    (hl : Stable (c.read l)) : Stable (c.enter .mark l.word).front := by
  obtain ⟨hlt,P,hf,hlen⟩ := hc.forest rfl
  rw [Cursor.enter_front]
  apply stable_cons_end hl
  intro rest
  apply triv_T _ hlt
  change (((c.read l ++ [_]) ++ rest).getD (c.e.p-1) ([],0)) = _
  rw [Cursor.read_eq,hf,← hlen]
  simp [List.append_assoc,List.getD_eq_getElem?_getD]

theorem stable_stem {c : Cursor} (hc : c.Bounded) {i : Items} (hi : Stable (c.read i)) :
    Stable (c.read (.unit i (.mark .nil .nil))) := by
  rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_nil]
  exact stable_enter_mark (Shaped.unit hc i.word)
    (by rw [Cursor.read_nil]; exact stable_enter_even hi (.inl rfl))

theorem Cursor.read_om (c : Cursor) (i : Items) :
    c.read (.om i) = c.read (.unit i (.mark .nil .nil)) ++
      [([c.addr i.word,c.addr i.word+1,c.addr i.word+2,c.addr i.word+3],1)] := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.addr,Head.row,Head.down,
    List.append_assoc,Nat.add_assoc]

theorem Cursor.read_unit_kf (c : Cursor) (i : Items) : c.read (.unit i .kf) = c.read (.om i) := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.addr,Head.row,Head.down,
    Head.push,List.append_assoc,Nat.add_assoc]

theorem Cursor.read_kf (c : Cursor) :
    c.read .kf = (c.enter .mark (Term.nil : Forest).word).front ++
      [([c.e.p,c.start,c.start+1,c.start+2],1)] := by
  simp [Cursor.read_eq,Cursor.enter,Term.word,FWord.join,FWord.headed,FWord.empty,Cursor.extra,
    Cursor.addr,Cursor.front,Head.row,Head.down,List.append_assoc,Nat.add_assoc]

theorem Cursor.read_pending_succ (c : Cursor) (n : ℕ) :
    c.read (Term.pending (n+1)) =
      (c.enter .mark (Term.pending n).word).front ++
        [DotConeDonorStep.shortR c.e.p (c.addr (Term.pending n).word)] := by
  rw [Cursor.enter_front]
  simp only [Cursor.read_eq,Term.word_pending,FWord.donorWord_succ,FWord.join,
    FWord.headed,FWord.empty,Cursor.extra,Cursor.addr,Head.row,Head.down,
    DotConeDonorStep.shortR,List.append_assoc]
  rfl

theorem stable_pending (n : ℕ) {c : Cursor} (hc : Shaped .forest c) (hp : Stable c.front) :
    Stable (c.read (Term.pending n)) := by
  induction n with
  | zero => rwa [Term.pending,Cursor.read_nil]
  | succ n ih =>
    rw [Cursor.read_pending_succ]
    exact stable_append_unsuitable (stable_enter_mark hc ih)
      (by simp [DotConeDonorStep.shortR,suitable])

theorem Term.stable (t : Term z) {c : Cursor} (hc : Shaped z c) (hp : Stable c.front) :
    Stable (c.read t) := by
  induction t generalizing c with
  | nil => rwa [Cursor.read_nil]
  | @node z i k hi hk =>
    rw [Cursor.read_node]
    exact hk (Shaped.enter hc.bound _ _ (fun h => Term.under_inner z (.inl h)))
      (stable_enter_node (hi hc hp))
  | @req z r i k hi hk =>
    rw [Cursor.read_req]
    exact hk (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_even (hi hc hp) (.inr (.inr ⟨r,rfl⟩)))
  | unit i l hi hl =>
    rw [Cursor.read_unit]
    exact hl (Shaped.unit hc.bound _) (stable_enter_even (hi hc hp) (.inl rfl))
  | mark l b hl hb =>
    rw [Cursor.read_mark]
    exact hb (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_mark hc (hl hc hp))
  | copy b k hb hk =>
    rw [Cursor.read_copy]
    exact hk (Shaped.enter hc.bound _ _ (by simp)) (stable_enter_even (hb hc hp) (.inr (.inl rfl)))
  | kf =>
    rw [Cursor.read_kf]
    exact stable_append_unsuitable
      (stable_enter_mark hc (by rw [Cursor.read_nil]; exact hp)) (by simp [suitable])
  | donors n => exact stable_pending (n+2) hc hp
  | om i hi =>
    rw [Cursor.read_om]
    exact stable_append_unsuitable (stable_stem hc.bound (hi hc hp)) (by simp [suitable])

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.stable


/-! The copy request of a captured owner, for owners in either form (generated from
`DeepItemsCapture`). The copied block is the owner row and its list; the copy fixes
every frame the list names because those frames lie below the owner's parent
(`Owner.Capt`). At the destination the list is re-emitted lifted to the new depth. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.Lanes.AstraA3 (Zone Regs)
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def headOf : Form → Head
  | none => .node
  | some c => .req c

theorem formRow_eq (f : Form) (st : List Fr) (p j : ℕ) :
    formRow f st p j = (headOf f).row ⟨p,0,0,0⟩ st j := by cases f <;> rfl

theorem Fr.map_sub_fix {f : Fr} {u t d : ℕ} (h : f.All (· < u)) : f.map (sub u t d) = f := by
  obtain ⟨x,y,z⟩ := h
  cases f; simp_all [Fr.map,sub]

namespace Owner

/-- A materialized owner: its row hung under `p` at index `j`, then its list. -/
def material (o : Owner) (s : Items) (p j : ℕ) : Pat :=
  formRow o.form o.st p j :: s.word.emit ⟨j,p,0,0⟩ o.st (j+1)

theorem material_length (o : Owner) (s : Items) (p j : ℕ) :
    (o.material s p j).length = 1+s.word.size := by
  simp [material,FWord.len,Nat.add_comm]

theorem read_source (o : Owner) (s : Items) :
    o.cursor.read s = (base ++ o.before) ++ o.material s o.parent o.idx := by
  rw [Cursor.read_eq,o.start]
  simp [cursor,Cursor.front,material,row_eq,List.append_assoc]

theorem source_cover (o : Owner) (s : Items) :
    ∀ row ∈ o.material s o.parent o.idx, ∀ v ∈ row.1,
      v ≤ o.cut s ∧ (v ≤ o.parent ∨ o.idx ≤ v) := by
  have hxy : o.parent < o.idx := o.lt
  have hx := o.ge
  rw [cut_eq]
  let A := fun v => v ≤ o.idx+1+s.word.size ∧ (v ≤ o.parent ∨ o.idx ≤ v)
  have ha : A o.idx := by dsimp [A]; omega
  have hp : A o.parent := by dsimp [A]; omega
  have h0 : A 0 := by dsimp [A]; omega
  have h1 : A 1 := by dsimp [A]; omega
  have h2 : A 2 := by dsimp [A]; omega
  have hst : ∀ f ∈ o.st, f.All A := by
    intro f hf
    obtain ⟨x,y,z⟩ := o.below f hf
    exact ⟨⟨by omega,.inl x⟩,⟨by omega,.inl y⟩,⟨by omega,.inl z⟩⟩
  intro row hr
  rcases List.mem_cons.1 hr with rfl | hr
  · rw [formRow_eq]
    exact (headOf o.form).row_all _ _ o.idx h0 h1 h2 ⟨hp,h0,h0,h0⟩ hst ha ⟨by omega,Or.inr (by omega)⟩
  · exact s.word.cover h0 h1 h2 _ _ _ ⟨ha,hp,h0,h0⟩ hst
      (fun _ hl hu => ⟨hu,Or.inr (by omega)⟩) _ hr

theorem source_map (o : Owner) (s : Items) {B : ℕ → Prop} (hc : o.Capt s B) {p j : ℕ}
    (hp : p ≠ 0) (hj : o.idx ≤ j) :
    (o.material s o.parent o.idx).map (mapRow (sub o.parent p (j-o.idx))) = o.material s p j := by
  let ψ := sub o.parent p (j-o.idx)
  have hs : Shift ψ o.idx (j-o.idx) := shift_sub o.ge hp o.lt
  have x : ψ o.parent = p := by simp [ψ,sub]
  have y : ψ o.idx = j := (hs.ge _ le_rfl).trans (by omega)
  have fix : ∀ r, o.Good r → look (o.st.map (Fr.map ψ)) r = look o.st r := fun r hr => by
    rw [look_map hs.z0]; exact Fr.map_sub_fix hr.2
  have e : (⟨o.idx,o.parent,0,0⟩ : Regs).map ψ = ⟨j,p,0,0⟩ := by simp [Regs.map,y,x,hs.z0]
  have e' : (⟨o.parent,0,0,0⟩ : Regs).map ψ = ⟨p,0,0,0⟩ := by simp [Regs.map,x,hs.z0]
  unfold material
  rw [List.map_cons,formRow_eq,(headOf o.form).map_row _ _ hs le_rfl,s.word.map hs _ _ _ (by omega),
    e,e',show o.idx+(j-o.idx) = j by omega,show o.idx+1+(j-o.idx) = j+1 by omega,
    s.emit_congr rfl hc.ok (fun r hr => (hc.good r hr).1) (by simp)
      (fun r hr => fix r (hc.good r hr)),formRow_eq]
  congr 1
  cases h : o.form with
  | none => rfl
  | some c => simp only [headOf,Head.row]; rw [fix c (hc.form c h)]

/-- The three heads capture the same owner and materialize it under different parents. -/
inductive Request (o : Owner) (i : Items)
  | unit
  | mark (j : ℕ) (hj : o.cut i < j)
  | copy (a j : ℕ) (ha : o.cut i < a) (hj : a < j)

namespace Request

variable {o : Owner} {i : Items}

def dst : o.Request i → ℕ
  | .unit => o.idx
  | .mark .. => o.cut i
  | .copy a .. => a

def index : o.Request i → ℕ
  | .unit => o.cut i
  | .mark j _ | .copy _ j .. => j

def row : o.Request i → Row × ℕ
  | .unit => ([o.parent,o.idx,o.cut i,o.cut i+1],1)
  | .mark j _ => ([o.parent,o.idx,o.cut i,j,j+1],2)
  | .copy a j .. => ([o.parent,o.idx,o.cut i,a,j,j+1],3)

theorem entry (r : o.Request i) {v : ℕ} (h : v ≤ o.cut i ∧ (v ≤ o.parent ∨ o.idx ≤ v)) :
    apEntry r.row.1 r.row.2 v = some (sub o.parent r.dst (r.index-o.idx) v) := by
  cases r with
  | unit => exact apEntry_C o.lt (o.lt_cut _) h.1 h.2
  | mark _ hj => exact apEntry_T o.lt (o.lt_cut _) hj h.1 h.2
  | copy _ _ ha hj => exact apEntry_K o.lt (o.lt_cut _) ha hj h.1 h.2

end Request
end Owner

def CopyStep (p q : Pat) := Raw.case p = .M ∧ copied p = some q

theorem Owner.Request.raw {o : Owner} {i : Items} {B : ℕ → Prop} (hc : o.Capt i B)
    (r : o.Request i) {P : Pat} (mid : Pat)
    (hP : P = (base ++ o.before) ++ o.material i o.parent o.idx ++ mid) :
    CopyStep (P ++ [r.row]) (P ++ o.material i r.dst r.index) := by
  have hy := o.lt_cut i
  have hx := o.ge
  have hxy : o.parent < o.idx := o.lt
  have hlen : r.row.2+2 ≤ r.row.1.length := by cases r <;> simp [Owner.Request.row]
  have lo : fromEnd r.row.1 (r.row.2+2) = o.idx := by cases r <;> rfl
  have hi : fromEnd r.row.1 (r.row.2+1) = o.cut i := by cases r <;> rfl
  have hmap : optMap (fun z : Row × ℕ => (ap z.1 r.row.1 r.row.2).map (fun s => (s,z.2)))
      (o.material i o.parent o.idx) = some (o.material i r.dst r.index) := by
    have dst : r.dst ≠ 0 := by cases r <;> simp only [Owner.Request.dst] <;> omega
    have idx : o.idx ≤ r.index := by cases r <;> simp only [Owner.Request.index] <;> omega
    rw [← o.source_map i hc dst idx]
    apply optMap_eq_map
    intro z hz
    rw [ap_of_entries (by rw [lo]; omega) (fun v hv => r.entry (o.source_cover i _ hz _ hv))]
    rfl
  have cp : copied (P ++ [r.row]) = some (P ++ o.material i r.dst r.index) := by
    rw [hP]
    apply copied_block hlen (by rw [lo]; rfl) _ (by simp [base]; omega) hmap
    rw [hi,lo,o.cut_eq,o.material_length]
    omega
  refine ⟨?_,cp⟩
  have plen : 2 ≤ P.length := by simp [hP,base]
  rw [Raw.case,if_neg (by simp; omega),cp,if_neg (Option.some_ne_none _),kind_concat (by omega)]
  cases r <;> simp [Owner.Request.row,show o.parent ≠ 0 by omega]

/-- The material of a captured owner hung at a cursor whose stack extends the owner's. -/
theorem Cursor.read_X (c : Cursor) (f : Form) (i : Term z) (k : Items)
    (hz : z = .items ∨ z = .forest ∨ z = .body) :
    c.read (Term.X f i k) = c.read i ++ formRow f c.st c.e.p (c.addr i.word) ::
      k.word.emit ⟨c.addr i.word,c.e.p,0,0⟩ c.st (c.addr i.word+1) := by
  rcases hz with rfl | rfl | rfl <;> cases f <;>
    simp [Term.X,Cursor.read_eq,Term.word,FWord.join,FWord.headed,Head.row,Head.down,Head.push,
      formRow,Cursor.addr,List.append_assoc] <;> rfl

theorem Owner.material_at (o : Owner) (s : Items) {B : ℕ → Prop} (hc : o.Capt s B) (c : Cursor)
    (Y : List Fr) (hst : c.st = o.st ++ Y) (i : Term z) (hz : z = .items ∨ z = .forest ∨ z = .body) :
    c.read (Term.X o.form i (s.lift o.st.length Y.length)) =
      c.read i ++ o.material s c.e.p (c.addr i.word) := by
  rw [c.read_X _ _ _ hz]
  unfold material
  congr 2
  · cases h : o.form with
    | none => rfl
    | some x => simp only [formRow]; rw [hst,look_append_left _ (hc.form x h).1]
  · have rel : Rel o.st.length Y.length B o.st c.st :=
      ⟨le_rfl,by simp [hst],fun r hr => (hc.good r hr).1,
        fun r hr _ => by rw [hst,look_append_left _ (hc.good r hr).1],fun r h1 h2 => by omega⟩
    exact s.emit_lift hc.ok rel (by simp) _ _

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Owner.source_map
#print axioms LogicUnity.CrossRepo.DotConeForest.Owner.Request.raw
#print axioms LogicUnity.CrossRepo.DotConeForest.Owner.material_at


/-! The pair placed after an Items list: four M calls (generated from `DeepItemsPair`),
now under an owner in either form. The fourth call is the copy request of the owner,
whose material is hung under the new copy head with the list lifted by one level. -/
namespace LogicUnity.CrossRepo.DotConeForest.Pair

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)
open LogicUnity.CrossRepo.DeepItems.Pair (unitRow markerRow shortOne oddRow copyRow longRow
  shortTwo outerRow ap_one ap_two ap_three odd_completion)

private theorem single {pre mid : Pat} {src req out : Row × ℕ}
    (hmin : 2≤pre.length)
    (lo : fromEnd req.1 (req.2+2)=pre.length+1)
    (hi : fromEnd req.1 (req.2+1)=pre.length+2)
    (hl : req.2+2≤req.1.length)
    (h : ap src.1 req.1 req.2=some out.1) (hs : out.2=src.2) :
    copied (pre++[src]++mid++[req])=some (pre++[src]++mid++[out]) := by
  apply copied_block hl lo.symm (by rw [hi,lo];simp) (by simp;omega)
  simp [optMap,h,←hs]

private theorem fold_triv {q : Pat} (ks : List ℕ)
    (h : ∀ k∈ks,∃ r,q[k]?=some r ∧ Triv q r) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) q=q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r,hr,ht⟩ := h k (by simp)
    simp only [List.foldl_cons,fullcomp_triv hr ht]
    exact ih (fun j hj => h j (by simp [hj]))

private theorem complete_last {p P out : Pat} {r : Row × ℕ}
    (cp : copied p=some (P++[r])) (s : suitable r.1=true)
    (hc : fullcomp (P++[r]) (P.length+1)=P++out) (hs : Stable P) :
    M p=some (P++out) := by
  unfold M
  rw [cp]
  change some (((List.range (P++[r]).length).reverse.filter _).foldl _ _)=_
  rw [List.length_append,List.length_singleton,List.range_succ,List.reverse_append]
  change some ((((P.length::(List.range P.length).reverse).filter _).foldl _ _))=_
  have last : suitable (((P++[r]).getD P.length ([],0)).1)=true := by simpa using s
  simp only [List.filter_cons,last,if_true,List.foldl_cons,hc]
  congr 1
  apply fold_triv
  intro k hk
  rw [List.mem_filter,List.mem_reverse,List.mem_range] at hk
  have lt := hk.1
  let z := P[k]
  have mem : z∈P := List.getElem_mem ..
  have he : (P++[r]).getD k ([],0)=z := by
    simp [z,List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  exact ⟨z,by simp [z,List.getElem?_append_left lt,List.getElem?_eq_getElem lt],
    hs out z mem (he ▸ hk.2)⟩

private theorem case_request {P : Pat} {r : Row × ℕ} {q : Pat} (hlen : 2≤P.length)
    (hm : M (P++[r])=some q) (hk : r.1.take 3≠[0,1,2]) : Raw.case (P++[r])=.M := by
  have hc : copied (P++[r])≠none := by intro h;rw [M,h] at hm;contradiction
  rw [Raw.case,if_neg (by simp;omega),if_neg hc,kind_concat (by omega)]
  simp [hk]

private theorem no_completion {P Q : Pat} (cp : copied P=some Q) (st : Stable Q) :
    M P=some Q := M_of_triv cp (fun r hr hs => by simpa using st [] r hr hs)

theorem _root_.LogicUnity.CrossRepo.DotConeForest.Owner.bounded (o : Owner) : o.cursor.Bounded := by
  have hpi : o.parent < o.idx := o.lt
  refine ⟨?_,fun f hf => ?_⟩
  · change o.idx < o.cursor.start ∧ o.parent < o.cursor.start ∧ 0 < o.cursor.start ∧ 0 < o.cursor.start
    rw [o.start]; omega
  · obtain ⟨x,y,z⟩ := o.below f hf
    change _ < o.cursor.start ∧ _ < o.cursor.start ∧ _ < o.cursor.start
    rw [o.start]; omega

theorem stem_eq (o : Owner) (i : Items) :
    o.cursor.read (.unit i (.mark .nil .nil)) =
      o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)] := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Head.row,Head.down,
    Owner.cut,Cursor.addr,Owner.cursor,unitRow,markerRow,List.append_assoc,Nat.add_assoc]

/-- The term reached by the pair: a unit over the list whose marker body is a copy head
with the material of the list under it. -/
def target (o : Owner) (i : Items) : Items :=
  .unit i (.mark .nil (.copy .nil (Term.X o.form .nil (i.lift o.st.length 1))))

theorem target_eq (o : Owner) (i : Items) {B : ℕ → Prop} (hc : o.Capt i B) :
    o.cursor.read (target o i) =
      (o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)]
        ++[copyRow o.parent o.idx (o.cut i)])++o.material i (o.cut i+2) (o.cut i+3) := by
  let c1 := o.cursor.enter .unit i.word
  let c2 := c1.enter .mark FWord.empty
  let c3 := c2.enter .copy FWord.empty
  have s1 : c1.start = o.cut i+1 := Cursor.enter_start ..
  have s2 : c2.start = o.cut i+2 := by rw [Cursor.enter_start,Cursor.addr,s1]; rfl
  have f1 : c1.front = o.cursor.read i ++ [unitRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front]; rfl
  have f2 : c2.front = c1.front ++ [markerRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front,Cursor.addr,s1]
    simp [Cursor.extra,Cursor.front,FWord.empty,Head.row,c1,Owner.enter_unit_e,markerRow]
  have e2 : c2.e = ⟨o.cut i+1,o.cut i,o.idx,o.parent⟩ := by
    show Head.mark.down c1.e (c1.addr FWord.empty) = _
    rw [Cursor.addr,s1]; rfl
  have f3 : c3.front = c2.front ++ [copyRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front,Cursor.addr,s2,e2]
    simp [Cursor.extra,Cursor.front,FWord.empty,Head.row,copyRow]
  have ep : c3.e.p = o.cut i+2 := by
    show c2.addr FWord.empty = _; rw [Cursor.addr,s2]; rfl
  have ad : c3.addr (Term.nil : Items).word = o.cut i+3 := by
    rw [Cursor.addr,Cursor.enter_start,Cursor.addr,s2]; rfl
  have h := o.material_at i hc c3 [o.frame i] rfl (Term.nil : Items) (.inl rfl)
  simp only [List.length_singleton] at h
  unfold target
  rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_copy]
  change c3.read _ = _
  rw [h,Cursor.read_nil,ep,ad,f3,f2,f1]
  simp [List.append_assoc]

/-- The four M calls of a pair placed after the list `i`. -/
theorem four_moves_forest (o : Owner) (i : Items) {B : ℕ → Prop} (hc : o.Capt i B)
    (hU : Stable (o.cursor.enter .unit i.word).front) :
    moves 4 (o.cursor.read (.om i)) = some (o.cursor.read (target o i)) := by
  let p := o.parent
  let j := o.idx
  let a := o.cut i
  let P := o.cursor.read i
  let S := P++[unitRow p j a,markerRow p j a]
  have hp : 3≤p := o.ge
  have pj : p<j := o.lt
  have ja : j<a := o.lt_cut i
  have plen : P.length+1=a := o.cursor.length_extra i.word
  have pmin : 2≤P.length := by
    have : P=base++o.cursor.extra i.word := rfl
    rw [this]; simp [base]
  have slen : S.length=a+1 := by simp [S]; omega
  have smin : 2≤S.length := by omega
  have st : Stable S := by
    have h : Stable (o.cursor.read (.unit i (.mark .nil .nil))) := by
      rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_nil]
      exact stable_enter_mark (Shaped.unit o.bounded i.word) (by rw [Cursor.read_nil]; exact hU)
    rwa [stem_eq] at h
  have sk : Stable (S++[copyRow p j a]) :=
    stable_append_unsuitable st (by simp [copyRow,suitable])
  have c₀ : copied (S++[shortOne a])=some (S++[oddRow p j a]) := by
    have h := @single (P++[unitRow p j a]) [] (markerRow p j a) (shortOne a) (oddRow p j a)
      (by simp;omega) (by change a+1=_;simp;omega) (by change a+2=_;simp;omega)
      (by change 3≤4;decide) (ap_one pj ja) rfl
    simpa [S,List.append_assoc] using h
  have m₀ := complete_last c₀ (by simp [oddRow,suitable]) (odd_completion plen ja) st
  have c₁ : copied ((S++[copyRow p j a])++[longRow p j a]) =
      some ((S++[copyRow p j a])++[shortTwo a]) := by
    have h := @single P [markerRow p j a,copyRow p j a] (unitRow p j a) (longRow p j a)
      (shortTwo a) pmin (by change a=_;omega) (by change a+1=_;omega)
      (by change 5≤7;decide) (ap_two pj ja) rfl
    simpa [S,List.append_assoc] using h
  have m₁ := no_completion c₁ (stable_append_unsuitable sk (by simp [shortTwo,suitable]))
  have c₂ : copied ((S++[copyRow p j a])++[shortTwo a]) =
      some ((S++[copyRow p j a])++[outerRow p j a]) := by
    have h := @single S [] (copyRow p j a) (shortTwo a) (outerRow p j a) smin
      (by change a+2=_;omega) (by change a+3=_;omega)
      (by change 3≤4;decide) (ap_three pj ja) rfl
    simpa only [List.append_nil] using h
  have m₂ := no_completion c₂ (stable_append_unsuitable sk (by simp [outerRow,suitable]))
  let r : o.Request i := .copy (a+2) (a+3) (by omega) (by omega)
  have h₃ := r.raw hc (P:=S++[copyRow p j a])
    [unitRow p j a,markerRow p j a,copyRow p j a] (by
      have e := o.read_source i
      simp only [S,P,e,List.append_assoc]
      rfl)
  have tgt : (S++[copyRow p j a])++o.material i (a+2) (a+3) = o.cursor.read (target o i) :=
    (target_eq o i hc).symm
  have c₃ : copied ((S++[copyRow p j a])++[outerRow p j a]) =
      some ((S++[copyRow p j a])++o.material i (a+2) (a+3)) := h₃.2
  have st₃ : Stable ((S++[copyRow p j a])++o.material i (a+2) (a+3)) := by
    rw [tgt,target,Cursor.read_unit]
    exact Term.stable _ (Shaped.unit o.bounded _) hU
  have m₃ := no_completion c₃ st₃
  have kmin : 2≤(S++[copyRow p j a]).length := by simp;omega
  have e₀ := case_request smin m₀ (by simp [shortOne]; omega)
  have e₁ := case_request kmin m₁ (by simp [longRow,show p≠0 by omega])
  have e₂ := case_request kmin m₂ (by simp [shortTwo])
  have e₃ : Raw.case ((S++[copyRow p j a])++[outerRow p j a])=.M := h₃.1
  have m₀' : M (S++[shortOne a])=some ((S++[copyRow p j a])++[longRow p j a]) := by
    simpa only [List.append_assoc,List.singleton_append] using m₀
  have start : o.cursor.read (.om i)=S++[shortOne a] := by
    rw [Cursor.read_om,stem_eq]
    rfl
  rw [start,← tgt]
  simp only [moves,e₀,m₀',e₁,m₁,e₂,m₂,e₃,m₃,if_true,Option.bind_some]

end LogicUnity.CrossRepo.DotConeForest.Pair

#print axioms LogicUnity.CrossRepo.DotConeForest.Pair.four_moves_forest


/-! Every move of the request grammar is a positive number of actual M calls
(generated from `DeepItemsMoves`). One call for the unit, marker, copy-head and request
captures, four for a pair. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

private theorem one_step {P Q : Pat} (hk : Raw.case P = .M) (hM : M P = some Q) :
    moves 1 P = some Q := by
  simp [moves,hk,hM]

private theorem of_copyStep {z} {u : Term z} {c : Cursor} {P : Pat}
    (cs : CopyStep P (c.read u)) (hc : Shaped z c) (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n P = some (c.read u) :=
  ⟨1,Nat.one_pos,
    one_step cs.1 (M_of_triv cs.2 (fun r hr hs => by simpa using u.stable hc hp [] _ hr hs))⟩

theorem Placed.inner {fs : List Cap} {own : Form} {A : ℕ → Prop} {c : Cursor}
    (hc : Placed z fs own A c) (hne : fs ≠ []) : z = .items ∨ z = .forest ∨ z = .body := by
  cases z with
  | roots => exact (hne (List.length_eq_zero_iff.1 (hc.len ▸ by simp [hc.zoned.top (.inl rfl)]))).elim
  | kids => exact (hne (List.length_eq_zero_iff.1 (hc.len ▸ by simp [hc.zoned.top (.inr rfl)]))).elim
  | items => exact .inl rfl
  | forest => exact .inr (.inl rfl)
  | body => exact .inr (.inr rfl)

private theorem donorWord_emit (n : ℕ) (e : Regs) (st : List Fr) (j : ℕ) :
    (FWord.donorWord n).emit e st j = DotConeDonorStep.donorPairs e.r e.q e.p j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FWord.donorWord_succ,DotConeDonorStep.donorPairs]
    simp only [FWord.join,ih,FWord.donorWord_size,FWord.headed,FWord.empty,
      Head.row,Head.down,DotConeDonorStep.markR,DotConeDonorStep.shortR]

theorem Cursor.read_pending (c : Cursor) (n : ℕ) :
    c.read (Term.pending n)=c.front++DotConeDonorStep.donorPairs c.e.r c.e.q c.e.p c.start n := by
  rw [Cursor.read_eq,Term.word_pending,donorWord_emit]

private theorem steps_stable {P : Pat} {p q c n : ℕ} (hp : 3≤p) (hpq : p<q) (hqc : q<c)
    (h : P.length+1=c) (sc : Stable (DotConeDonorStep.closeR P p q c n)) :
    let j := c+1+2*n
    moves 2 (DotConeDonorStep.input P p q c (n+1))=
      some (DotConeDonorStep.input (DotConeDonorStep.head P p q c n) j (j+1) (j+2) n) := by
  open DotConeDonorStep in
  exact (by
    let j := c+1+2*n
    let Q := input (head P p q c n) j (j+1) (j+2) n
    have s2 := stable_second h sc
    have m1 := m_open hpq hqc h sc
    have m2 : M (head P p q c n ++ [longR p q c j])=some Q :=
      M_of_triv (second_copied hpq hqc h) (by simpa only [List.append_nil] using s2 [])
    have htag {L R : Pat} {r : Row×ℕ} (l : 2≤L.length) (m : M (L++[r])=some R)
        (x : r.1.take 3≠[0,1,2]) : Raw.case (L++[r])=.M := by
      have ok : copied (L++[r])≠none := by intro e;rw [M,e] at m;contradiction
      rw [Raw.case,if_neg (by simp;omega),if_neg ok,kind_concat (by omega)]
      simp [x]
    have hclose : 2≤(closeR P p q c n).length := by
      simp only [closeR,List.length_append,List.length_singleton,inputLen h]
      omega
    have hhead : 2≤(head P p q c n).length := by
      simp only [head,List.length_append,List.length_singleton];omega
    have k1 : Raw.case (input P p q c (n+1))=.M := by
      rw [input_succ] at m1 ⊢
      exact htag hclose m1 (by simp [shortR];omega)
    have k2 : Raw.case (head P p q c n ++ [longR p q c j])=.M :=
      htag hhead m2 (by simp [longR];omega)
    dsimp only
    rw [moves,if_pos k1,m1,Option.bind_some,moves,if_pos k2,m2,Option.bind_some,moves])

theorem Cursor.read_open_donors (c : Cursor) (n : ℕ) :
    let j := c.start+2*n
    let P := c.front++DotConeDonorStep.donorPairs c.e.r c.e.q c.e.p c.start n++
      [DotConeDonorStep.markR c.e.r c.e.q c.e.p j,
        DotConeDonorStep.copyR c.e.r c.e.q c.e.p j]
    c.read (.mark (Term.pending n) (.copy .nil (.unit .nil (Term.pending n))))=
      DotConeDonorStep.input P j (j+1) (j+2) n := by
  dsimp only
  rw [Cursor.read_eq]
  simp only [Term.word,Term.word_pending,FWord.join,FWord.headed,FWord.empty,
    Head.row,Head.down,Head.push,FWord.donorWord_size,donorWord_emit,Nat.add_zero,
    DotConeDonorStep.input,DotConeDonorStep.markR,DotConeDonorStep.copyR,DotConeDonorStep.unitR,
    Cursor.front,List.nil_append,List.append_assoc,List.cons_append]

theorem Term.Move.raw {z} {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} {c : Cursor} (hc : Placed z fs own A c) (ht : t.Ok A fs.length)
    (hp : Stable c.front) :
    ∃ n, 0 < n ∧ moves n (c.read t) = some (c.read u) := by
  have hsh := Shaped.of_zoned hc.zoned
  induction h generalizing A c with
  | @node z fs own i k k' h ih =>
    simp only [Cursor.read_node]
    exact ih (hc.node i) ht.2 (stable_enter_node (i.stable hsh hp)) (Shaped.of_zoned (hc.node i).zoned)
  | @req z fs own r i k k' h ih =>
    have hne : fs ≠ [] := fun e => by have := (hc.chain r ht.1).1; simp [e] at this
    have hz : z ≠ .roots := by
      rcases hc.inner hne with e | e | e <;> rw [e] <;> simp
    simp only [Cursor.read_req]
    exact ih (hc.req hz ht.1 i) ht.2.2 (stable_enter_even (i.stable hsh hp) (.inr (.inr ⟨r,rfl⟩)))
      (Shaped.of_zoned (hc.req hz ht.1 i).zoned)
  | @unit fs own i l l' h ih =>
    simp only [Cursor.read_unit]
    have hl : l.Ok A (fs ++ [(⟨own,i⟩ : Cap)]).length := by simpa using ht.2
    exact ih (hc.unit i ht.1) hl (stable_enter_even (i.stable hsh hp) (.inl rfl))
      (Shaped.of_zoned (hc.unit i ht.1).zoned)
  | @mark fs own l b b' h ih =>
    simp only [Cursor.read_mark]
    exact ih (hc.mark l) ht.2 (stable_enter_mark hsh (l.stable hsh hp)) (Shaped.of_zoned (hc.mark l).zoned)
  | @deep fs own b k k' h ih =>
    simp only [Cursor.read_copy]
    exact ih (hc.copy b) ht.2 (stable_enter_even (b.stable hsh hp) (.inr (.inl rfl)))
      (Shaped.of_zoned (hc.copy b).zoned)
  | @unit0 fs own i =>
    obtain ⟨o,rfl,hform,hgood,hown⟩ := hc.items rfl
    have hlen : o.st.length = fs.length := hc.len
    have capt : o.Capt i A := ⟨by rw [hlen]; exact ht.1,hgood,fun x hx => hown x (hform ▸ hx)⟩
    have cs := (Owner.Request.unit (o := o) (i := i)).raw capt (P := o.cursor.read i) []
      (by rw [List.append_nil]; exact o.read_source i)
    have tg := o.material_at i capt o.cursor [] (by simp [Owner.cursor]) i (.inl rfl)
    simp only [List.length_nil,Term.lift_zero] at tg
    have rd : o.cursor.read (.unit i .nil) = o.cursor.read i ++ [Owner.Request.unit.row (o := o) (i := i)] := by
      rw [Cursor.read_unit,Cursor.read_nil,Cursor.enter_front]; rfl
    rw [rd,← hform]
    exact of_copyStep (u := Term.X o.form i i) (c := o.cursor) (by rw [tg]; exact cs) hsh hp
  | @mark0 gs F own l =>
    obtain ⟨gs',F',o,B,hfs,hcur,hform,hcapt⟩ := hc.forest rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hlen : o.st.length = gs.length := by
      have := hc.len; simp [Owner.enter_unit_st] at this; omega
    have hcj : o.cut F.list < (o.cursor.enter .unit F.list.word).addr l.word := by
      simp only [Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
    let r := Owner.Request.mark (o := o) (i := F.list) _ hcj
    let mid := Head.unit.row o.cursor.e o.cursor.st (o.cut F.list) ::
      l.word.emit (o.cursor.enter .unit F.list.word).e (o.cursor.enter .unit F.list.word).st
        (o.cursor.enter .unit F.list.word).start
    have he : (o.cursor.enter .unit F.list.word).read l =
        (base ++ o.before) ++ o.material F.list o.parent o.idx ++ mid := by
      rw [Cursor.read_eq,Cursor.enter_front,show base ++ o.cursor.extra F.list.word =
        o.cursor.read F.list from rfl,o.read_source]
      simp [mid,List.append_assoc]; rfl
    have cs := r.raw hcapt mid he
    have rd : (o.cursor.enter .unit F.list.word).read (.mark l .nil) =
        (o.cursor.enter .unit F.list.word).read l ++ [r.row] := by
      rw [Cursor.read_mark,Cursor.read_nil,Cursor.enter_front]; rfl
    have tg := o.material_at F.list hcapt (o.cursor.enter .unit F.list.word) [o.frame F.list] rfl l
      (.inr (.inl rfl))
    simp only [List.length_singleton] at tg
    rw [rd,← hform,← hlen]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @copy gs F own b =>
    obtain ⟨gs',F',o,l,B,hfs,hcur,hform,hcapt⟩ := hc.body rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hds : ((o.cursor.enter .unit F.list.word).enter .mark l.word).st = o.st ++ [o.frame F.list] := rfl
    have hlen : o.st.length = gs.length := by
      have := hc.len; rw [hds] at this; simp at this; omega
    let c1 := o.cursor.enter .unit F.list.word
    let d := c1.enter .mark l.word
    have hca : o.cut F.list < c1.addr l.word := by
      simp only [c1,Cursor.addr]; rw [Cursor.enter_start]; unfold Owner.cut; omega
    have haj : c1.addr l.word < d.addr b.word := by
      show c1.addr l.word < d.start + b.word.size
      rw [show d.start = c1.addr l.word + 1 from Cursor.enter_start ..]; omega
    let r := Owner.Request.copy (o := o) (i := F.list) _ _ hca haj
    let mid := Head.unit.row o.cursor.e o.cursor.st (o.cut F.list) ::
      (l.word.emit c1.e c1.st c1.start ++ Head.mark.row c1.e c1.st (c1.addr l.word) ::
        b.word.emit d.e d.st d.start)
    have he : d.read b = (base ++ o.before) ++ o.material F.list o.parent o.idx ++ mid := by
      rw [Cursor.read_eq,Cursor.enter_front,show base ++ c1.extra l.word = c1.read l from rfl,
        Cursor.read_eq,Cursor.enter_front,show base ++ o.cursor.extra F.list.word =
        o.cursor.read F.list from rfl,o.read_source]
      simp [mid,List.append_assoc]; rfl
    have cs := r.raw hcapt mid he
    have rd : d.read (.copy b .nil) = d.read b ++ [r.row] := by
      rw [Cursor.read_copy,Cursor.read_nil,Cursor.enter_front]; rfl
    have tg := o.material_at F.list hcapt d [o.frame F.list] rfl b (.inr (.inr rfl))
    simp only [List.length_singleton] at tg
    change ∃ n, 0 < n ∧ moves n (d.read _) = some (d.read _)
    rw [rd,← hform,← hlen]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @reqLeaf z fs own r i hr =>
    obtain ⟨o,B,hform,hst,hlook,⟨mid0,hmid⟩,hcapt⟩ := hc.frames r hr
    have hz := hc.inner (List.ne_nil_of_length_pos (by omega))
    obtain ⟨-,-,-,hcc⟩ := hc.chain r ht.1
    rw [hlook] at hcc
    have hrl : r < c.st.length := hc.len ▸ hr
    have hostl : o.st.length = r := by rw [hst,List.length_take]; omega
    have haj : c.e.p < c.addr i.word := hc.zoned.lt_start.trans_le (c.addr_ge _)
    let rq := Owner.Request.copy (o := o) (i := (fs[r]'hr).list) c.e.p (c.addr i.word) hcc haj
    have he : c.read i = (base ++ o.before) ++ o.material (fs[r]'hr).list o.parent o.idx ++
        (mid0 ++ i.word.emit c.e c.st c.start) := by
      rw [Cursor.read_eq,← hmid,o.read_source]; simp [List.append_assoc]
    have cs := rq.raw hcapt _ he
    have rd : c.read (.req r i .nil) = c.read i ++ [rq.row] := by
      rw [Cursor.read_req,Cursor.read_nil,Cursor.enter_front]
      show _ ++ [reqRow (look c.st r) c.e.p (c.addr i.word)] = _
      rw [hlook]; rfl
    have hY : c.st = o.st ++ c.st.drop r := by rw [hst,List.take_append_drop]
    have tg := o.material_at (fs[r]'hr).list hcapt c (c.st.drop r) hY i hz
    have e1 : (c.st.drop r).length = fs.length - r := by simp [hc.len]
    rw [e1,hostl,hform] at tg
    rw [rd]
    exact of_copyStep (by rw [tg]; exact cs) hsh hp
  | @om fs own i =>
    obtain ⟨o,rfl,hform,hgood,hown⟩ := hc.items rfl
    have hlen : o.st.length = fs.length := hc.len
    have capt : o.Capt i A := ⟨by rw [hlen]; exact ht,hgood,fun x hx => hown x (hform ▸ hx)⟩
    have hU : Stable (o.cursor.enter .unit i.word).front := stable_enter_even (i.stable hsh hp) (.inl rfl)
    refine ⟨4,by decide,?_⟩
    have h := Pair.four_moves_forest o i capt hU
    rw [h]; unfold Pair.target; rw [hform,hlen]
  | @kf gs F own =>
    obtain ⟨gs',F',o,B,hfs,hcur,hform,hcapt⟩ := hc.forest rfl
    obtain ⟨rfl,hF⟩ := List.append_inj' hfs rfl
    obtain rfl := List.singleton_inj.1 hF
    subst hcur
    have hlen : o.st.length = gs.length := by
      have := hc.len; simp [Owner.enter_unit_st] at this; omega
    refine ⟨4,by decide,?_⟩
    have h := Pair.four_moves_forest o F.list hcapt hp
    rw [← Cursor.read_unit_kf] at h
    simp only [Pair.target,Cursor.read_unit] at h
    rw [hform,hlen] at h
    exact h

  | donors n =>
    obtain ⟨o,i,rfl⟩ := hc.zoned.forest rfl
    let d := o.cursor.enter .unit i.word
    have F := Shaped.unit (c := o.cursor) (by
      change o.cursor.Bounded
      have H := o.start
      refine ⟨?_,?_⟩
      · change o.idx < o.cursor.start ∧ o.parent < o.cursor.start ∧ 0 < o.cursor.start ∧ 0 < o.cursor.start
        have := o.lt
        change o.parent < o.idx at this
        omega
      · intro f hf
        obtain ⟨a,b,c⟩ := o.below f hf
        have := o.lt
        change o.parent < o.idx at this
        exact ⟨by omega,by omega,by omega⟩) i.word
    refine ⟨2,by decide,?_⟩
    change moves 2 (d.read (Term.pending (n+2))) =
      some (d.read (.mark (Term.pending (n+1)) (.copy .nil (.unit .nil (Term.pending (n+1))))))
    have parent : d.e.r < d.e.q := o.lt
    have cut : d.e.q < d.e.p := o.lt_cut i
    have fr : d.front=(o.cursor.read i)++[DotConeDonorStep.unitR d.e.r d.e.q d.e.p] := by
      rw [Cursor.enter_front]
      rfl
    have eq : (o.cursor.read i).length+1=d.e.p := o.cursor.length_extra i.word
    have ds : d.start=d.e.p+1 := Cursor.enter_start .. 
    have sc := stable_enter_mark F (stable_pending (n+1) F hp)
    change Stable ((d.enter .mark (Term.pending (n+1)).word).front) at sc
    rw [Cursor.enter_front] at sc
    change Stable (d.read (Term.pending (n+1)) ++
      [Head.mark.row d.e d.st (d.addr (Term.pending (n+1)).word)]) at sc
    rw [Cursor.read_pending,fr,ds] at sc
    have cc : DotConeDonorStep.closeR (o.cursor.read i) d.e.r d.e.q d.e.p (n+1) =
        (o.cursor.read i ++ [DotConeDonorStep.unitR d.e.r d.e.q d.e.p]) ++
          DotConeDonorStep.donorPairs d.e.r d.e.q d.e.p (d.e.p+1) (n+1) ++
          [DotConeDonorStep.markR d.e.r d.e.q d.e.p (d.e.p+1+2*(n+1))] := rfl
    have js : d.addr (Term.pending (n+1)).word=d.e.p+1+2*(n+1) := by
      rw [Cursor.addr,Term.word_pending,FWord.donorWord_size,ds]
    have tag : Head.mark.row d.e d.st (d.addr (Term.pending (n+1)).word)=
        DotConeDonorStep.markR d.e.r d.e.q d.e.p (d.e.p+1+2*(n+1)) := by rw [js];rfl
    rw [tag,←cc] at sc
    rw [Cursor.read_pending,Cursor.read_open_donors,fr,ds]
    simpa only [DotConeDonorStep.input,DotConeDonorStep.head,DotConeDonorStep.closeR,
      List.append_assoc,List.cons_append,List.nil_append] using steps_stable (p:=d.e.r) o.ge parent cut eq sc

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.Move.raw


/-! The limit rule of the request grammar (generated from `DeepItemsLimits`): a last
leaf repeats its parent block, now also under a request (`Lim.reqLeaf`). Only the
bounds of the cursor are used. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

namespace Cursor

theorem read_leaf (c : Cursor) (i : Term z) :
    c.read (.node i .nil) = c.read i ++ [nodeRow c.e.p (c.addr i.word)] := by
  rw [read_node,read_nil,enter_front]; rfl

private theorem rep_addr (c : Cursor) (step : Term z → Term z) (u : FWord)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.addr (Term.rep step n i).word = c.addr i.word+u.size*n := by
  induction n with
  | zero => simp [Term.rep_zero]
  | succ n ih =>
    rw [Term.rep_succ,hs]
    change c.start+((Term.rep step n i).word.size+u.size) = _
    rw [← Nat.add_assoc,← addr,ih,Nat.mul_succ,Nat.add_assoc]

theorem read_join (c : Cursor) (step : Term z → Term z) (u : FWord)
    (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) :
    c.read (step i) = c.read i ++ u.emit c.e c.st (c.addr i.word) := by
  simp only [read_eq,hs,FWord.join,addr,List.append_assoc]

private theorem read_rep (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : FWord)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i : Term z) (n : ℕ) :
    c.read (Term.rep step n i) = c.read i ++
      (u.layout hu c.e c.st c.start c.start_ge hc.1 hc.2).blocks (c.addr i.word) n := by
  induction n with
  | zero => simp [Term.rep_zero,Layout.blocks]
  | succ n ih =>
    rw [Term.rep_succ,c.read_join _ _ hs,rep_addr _ _ _ hs,ih,Layout.blocks,List.append_assoc]
    rfl

private theorem leaf_family (c : Cursor) (hc : c.Bounded) (step : Term z → Term z) (u : FWord)
    (hu : 0 < u.size) (hs : ∀ i, (step i).word = i.word.join u) (i t : Term z) (j : ℕ)
    (he : c.read t = c.read (step i) ++ [nodeRow (c.addr i.word) j]) :
    Raw.case (c.read t) = .limit ∧
    ∀ m, E (c.read t) m = some (c.read (Term.rep step (2^m) i)) := by
  let b := u.layout hu c.e c.st c.start c.start_ge hc.1 hc.2
  have ha := c.addr_ge i.word
  have h3 := c.start_ge.trans ha
  rw [he]
  refine ⟨?_,fun m => ?_⟩
  · change Raw.case ((base ++ _) ++ _) = _
    rw [case_node,if_neg (by omega)]
  · rw [c.read_join step u hs,c.read_rep hc step u hu hs]
    exact b.E_leaf (c.length_extra _) ha h3 j m

end Cursor

/-- A limit of the grammar is a limit of the actual tape: `E` at `m` gives the encoded
`m`-th child. -/
theorem Term.Lim.raw {t : Term z} {f} (h : Term.Lim t f) (c : Cursor) (hc : c.Bounded) :
    Raw.case (c.read t) = .limit ∧ ∀ m, E (c.read t) m = some (c.read (f m)) := by
  induction h generalizing c with
  | @node z i k f h ih =>
    simp only [Cursor.read_node]
    exact ih _ (c.bounded_enter _ _ hc)
  | @req z r i k f h ih =>
    simp only [Cursor.read_req]
    exact ih _ (c.bounded_enter _ _ hc)
  | @unit i l f h ih =>
    simp only [Cursor.read_unit]
    exact ih _ (c.bounded_enter _ _ hc)
  | @mark l b f h ih =>
    simp only [Cursor.read_mark]
    exact ih _ (c.bounded_enter _ _ hc)
  | @deep b k f h ih =>
    simp only [Cursor.read_copy]
    exact ih _ (c.bounded_enter _ _ hc)
  | @nodeLeaf z i k =>
    apply c.leaf_family hc (fun j => .node j k) (.headed .node k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .node i.word).addr k.word)
    rw [c.read_node,c.read_node,(c.enter .node i.word).read_leaf]; rfl
  | @reqLeaf z r i k =>
    apply c.leaf_family hc (fun j => .req r j k) (.headed (.req r) k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter (.req r) i.word).addr k.word)
    rw [c.read_req,c.read_req,(c.enter (.req r) i.word).read_leaf]; rfl
  | unitLeaf i l =>
    apply c.leaf_family hc (fun j => .unit j l) (.headed .unit l.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) i _ ((c.enter .unit i.word).addr l.word)
    rw [c.read_unit,c.read_unit,(c.enter .unit i.word).read_leaf]; rfl
  | markLeaf l b =>
    apply c.leaf_family hc (fun j => .mark j b) (.headed .mark b.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) l _ ((c.enter .mark l.word).addr b.word)
    rw [c.read_mark,c.read_mark,(c.enter .mark l.word).read_leaf]; rfl
  | copyLeaf b k =>
    apply c.leaf_family hc (fun x => .copy x k) (.headed .copy k.word) (by change 0 < 1+_; omega)
      (fun _ => rfl) b _ ((c.enter .copy b.word).addr k.word)
    rw [c.read_copy,c.read_copy,(c.enter .copy b.word).read_leaf]; rfl

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.Lim.raw

#print axioms LogicUnity.CrossRepo.DotConeForest.Cursor.read_open_donors
