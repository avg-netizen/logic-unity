import LogicUnity.CrossRepo.WideStemForestEmit

/-! A focus is the left context at a live leaf, including
its real enclosing stems. Both the prefix and the parent
address are recovered directly from the literal encoding. -/
namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadBody
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

def Wood.leaf (k : ℕ) : Wood := .snoc .nil k .nil

def Focus.before (F : Focus) (W : Wood) : Focus :=
  match F with
  | .root L => .root (L.append W)
  | .child outer k L => .child outer k (L.append W)

theorem Focus.before_plug (F : Focus) (W K : Wood) :
    (F.before W).plug K=F.plug (W.append K) := by
  cases F <;> simp only [Focus.before,Focus.plug,append_assoc]

theorem leaf_focus (A : Wood) (nonempty : A≠.nil) :
    ∃ (F : Focus) (k : ℕ),A=F.plug (Wood.leaf k) := by
  have all : ∀ W, W≠.nil→∀ G : Focus, ∃ (F : Focus) (k : ℕ),G.plug W=F.plug (Wood.leaf k) := by
    intro W hn G
    induction W generalizing G with
    | nil => contradiction
    | snoc L k K _ ih =>
      cases K with
      | nil =>
        refine ⟨G.before L,k,?_⟩
        rw [Focus.before_plug]
        rfl
      | snoc I l J =>
        let X := Focus.child (G.before L) k .nil
        obtain ⟨F,n,eq⟩ := ih (by intro h; cases h) X
        refine ⟨F,n,?_⟩
        rw [←eq]
        simp only [X,Focus.plug,append_nil_left,Focus.before_plug,Wood.append]
  obtain ⟨F,k,e⟩ := all A nonempty (.root .nil)
  exact ⟨F,k,(append_nil_left A).symm.trans e⟩

structure View where
  pre : Pat
  owner : ℕ

def View.start (V : View) := V.pre.length+1

def view {h d : ℕ} (C : Body h d) : Focus→View
  | .root L => ⟨C.prefix++emit C.H C.H.a (C.prefix.length+1) L,C.H.a⟩
  | .child F k L =>
    let V := view C F
    let j := V.start
    let start := V.pre++[firstRow C.H.s C.H.t V.owner j]++leads C.H V.owner j (j+1) k
    ⟨start++emit C.H j (j+1+k) L,j⟩

def closed {h d : ℕ} (C : Body h d) (W : Wood) : Pat :=
  C.prefix++emit C.H C.H.a (C.prefix.length+1) W

def marked {h d : ℕ} (C : Body h d) (F : Focus) : Pat :=
  (view C F).pre++[nodeRow (view C F).owner (view C F).start]

theorem view_child_start {h d : ℕ} (C : Body h d) (F : Focus) (k : ℕ) (L : Wood) :
    (view C (.child F k L)).start=(view C F).start+1+k+L.rows := by
  simp only [View.start,view,List.length_append,List.length_singleton,leads_length,emit_length]
  omega

theorem view_prefix {h d : ℕ} (C : Body h d) (F : Focus) : C.prefix<+:(view C F).pre := by
  induction F with
  | root L => exact List.prefix_append ..
  | child F k L ih =>
    change C.prefix<+:((view C F).pre++[_]++leads ..)++emit ..
    exact ((ih.trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem view_order {h d : ℕ} (C : Body h d) (F : Focus) :
    C.H.a≤(view C F).owner ∧ (view C F).owner<(view C F).start := by
  induction F with
  | root L =>
    have len := C.addr
    have pos := C.nonempty
    refine ⟨le_rfl,?_⟩
    simp only [view,View.start,Body.prefix,List.length_append,emit_length]
    omega
  | child F k L ih =>
    rw [view_child_start]
    change C.H.a≤(view C F).start ∧ (view C F).start<(view C F).start+1+k+L.rows
    omega

theorem view_stable {h d : ℕ} (C : Body h d) (F : Focus) : Stable (view C F).pre := by
  induction F with
  | root L => exact emit_stable C.stable C.H C.H.a (C.prefix.length+1) L
  | child F k L ih =>
    let V := view C F
    let j := V.start
    have first : Stable (V.pre++[firstRow C.H.s C.H.t V.owner j]) :=
      stable_even_suffix ih (by simp [firstRow,WideWarmRibbon.X_head,suitable])
    have stems := stable_even_suffix first (leads_even C.H V.owner j (j+1) k)
    exact emit_stable stems C.H j (j+1+k) L

theorem closed_focused {h d : ℕ} (C : Body h d) (F : Focus) (W : Wood) :
    closed C (F.plug W)=(view C F).pre++emit C.H (view C F).owner (view C F).start W := by
  induction F generalizing W with
  | root L =>
    change C.prefix++emit C.H C.H.a (C.prefix.length+1) (L.append W)=
      (C.prefix++emit C.H C.H.a (C.prefix.length+1) L)++
      emit C.H C.H.a ((C.prefix++emit C.H C.H.a (C.prefix.length+1) L).length+1) W
    rw [emit_append,List.length_append,emit_length,
      show C.prefix.length+L.rows+1=C.prefix.length+1+L.rows by omega,List.append_assoc]
  | child F k L ih =>
    rw [Focus.plug,ih,view_child_start]
    let V := view C F
    change V.pre++emit C.H V.owner V.start (.snoc .nil k (L.append W))=_
    simp only [emit,Wood.rows,Nat.add_zero,List.nil_append,emit_append,view,List.append_assoc,V]

theorem closed_leaf {h d : ℕ} (C : Body h d) (F : Focus) (k : ℕ) :
    closed C (F.plug (Wood.leaf k))=
      ((view C F).pre++[firstRow C.H.s C.H.t (view C F).owner (view C F).start])++
       leads C.H (view C F).owner (view C F).start ((view C F).start+1) k := by
  rw [closed_focused]
  simp [Wood.leaf,emit,Wood.rows,List.append_assoc]

theorem marked_limit {h d : ℕ} (C : Body h d) (F : Focus) : case (marked C F)=.limit := by
  obtain ⟨D,e⟩ := C.valid.starts.trans (view_prefix C F)
  unfold marked
  rw [←e,case_node]
  have := C.H.old
  have := (view_order C F).1
  simp [show (view C F).owner≠0 by omega]

end LogicUnity.CrossRepo.WideStemForest
