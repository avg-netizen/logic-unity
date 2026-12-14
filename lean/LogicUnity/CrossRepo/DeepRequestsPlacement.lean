import LogicUnity.CrossRepo.DeepRequestsLift

/-! Placement invariants for the request grammar.

`Zoned z c` is the structural shape of a cursor (what stability needs). `Placed z fs own A c`
adds the captured frames: for every frame level an owner whose list is already on the
tape, with the frame triple on the stack, and the scoping facts that make a later copy
of that list fix every frame its requests name. -/
namespace LogicUnity.CrossRepo.DeepRequests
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

end LogicUnity.CrossRepo.DeepRequests
