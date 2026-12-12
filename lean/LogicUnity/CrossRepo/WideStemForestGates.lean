import LogicUnity.CrossRepo.WideStemForestOuter
import LogicUnity.CrossRepo.WideStemEmitNames

/-! At an internal gate the raw E operation copies the
whole last subtree without its pending terminal marker.
At an external gate it keeps the last affine copy of
the same underlying bare body. -/
namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadTail
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.RawBLPWellFormed

def Wood.tree (k : ℕ) (K : Wood) : Wood := .snoc .nil k K

theorem rows_rep (W : Wood) (k : ℕ) (K : Wood) :
    ∀ n,(W.rep k K n).rows=W.rows+(k+1+K.rows)*n
  | 0 => by simp [Wood.rep]
  | n+1 => by
    rw [Wood.rep,Wood.rows,rows_rep,Nat.mul_succ]
    omega

theorem rep_ne_nil (W : Wood) (k : ℕ) (K : Wood) (m : ℕ) (h : 0<m) :
    W.rep k K m≠.nil := by
  cases m with
  | zero => omega
  | succ n => simp [Wood.rep]

theorem append_ne_nil (A : Wood) {B : Wood} (b : B≠.nil) : A.append B≠.nil := by
  cases B <;> simp_all [Wood.append]

theorem plug_ne_nil (F : Focus) {W : Wood} (h : W≠.nil) : F.plug W≠.nil := by
  induction F generalizing W with
  | root L => exact append_ne_nil L h
  | child F k L ih =>
    exact ih (by intro e; cases e)

theorem emitted_blocks (H : Head) {a j : ℕ} (lo : H.a≤a) (hi : a<j)
    (k : ℕ) (K : Wood) (n : ℕ) :
    let W := emit H a j (Wood.tree k K)
    let len : 0<W.length := by rw [emit_length]; simp [Wood.tree,Wood.rows]
    let bd := emit_bounds H lo hi.le (Wood.tree k K)
    let F := suffixLayout j W len (by simpa only [W,emit_length] using bd)
    F.blocks j n=emit H a j (Wood.nil.rep k K n) := by
  let W := emit H a j (Wood.tree k K)
  have len : 0<W.length := by dsimp only [W]; rw [emit_length]; simp [Wood.tree,Wood.rows]
  let bd := emit_bounds H lo hi.le (Wood.tree k K)
  let F := suffixLayout j W len (by simpa only [W,emit_length] using bd)
  change F.blocks j n=_
  have width : F.width=k+1+K.rows := by
    change W.length=_
    simp [W,emit_length,Wood.tree,Wood.rows]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.blocks,ih]
    have shape : Wood.nil.rep k K (n+1)=(Wood.nil.rep k K n).append (Wood.tree k K) := by
      rfl
    rw [shape,emit_append]
    congr 1
    change W.map (mapRow (sh j (j+F.width*n-j)))=_
    rw [Nat.add_sub_cancel_left]
    change (emit H a j (Wood.tree k K)).map (mapRow (sh j (F.width*n)))=_
    rw [emit_shift H (lo.trans hi.le) le_rfl,show sh j (F.width*n) a=a from if_pos hi,width,rows_rep]
    simp only [Wood.rows,Nat.zero_add]

theorem internal_gate {h d : ℕ} (C : Body h d) (F : Focus) (k : ℕ) (K : Wood) (m : ℕ) :
    E (marked C (.child F k K)) (m+1)=
      some (closed C (F.plug (Wood.nil.rep k K (2^(m+1))))) := by
  let V := view C F
  let j := V.start
  let a := V.owner
  let W := emit C.H a j (Wood.tree k K)
  obtain ⟨lo,hi⟩ := view_order C F
  have lower : 3≤j := by have := C.H.old; change 3≤(view C F).start; omega
  have len : 0<W.length := by dsimp only [W]; rw [emit_length]; simp [Wood.tree,Wood.rows]
  have bd : ∀ r∈W,∀ x∈r.1,x≤j+W.length := by
    dsimp only [W]
    rw [emit_length]
    exact emit_bounds C.H lo hi.le _
  have body : (view C (.child F k K)).pre=V.pre++W := by
    simp [V,j,a,W,Wood.tree,emit,Wood.rows,view,List.append_assoc]
  have owner : (view C (.child F k K)).owner=j := rfl
  unfold marked
  rw [body,owner]
  have raw := E_suffix (show V.pre.length+1=j from rfl) lower len bd
    ((view C (.child F k K)).start) (m+1)
  rw [closed_focused]
  have blocks := emitted_blocks C.H lo hi k K (2^(m+1))
  change (suffixLayout j W len bd).blocks j (2^(m+1))=
    emit C.H a j (Wood.nil.rep k K (2^(m+1))) at blocks
  rw [blocks] at raw
  exact raw

theorem root_gate {h d : ℕ} (C : Body h d) (W : Wood) (v : Valid (marked C (.root W))) (m : ℕ) :
    ∃ D : Body h d,C.reads D ∧ E (marked C (.root W)) (m+1)=some (closed D W) := by
  let T := emit C.H C.H.a (C.prefix.length+1) W
  have shape : marked C (.root W)=suffixGate C T := by
    unfold marked suffixGate
    change (C.prefix++T)++[nodeRow C.H.a ((C.prefix++T).length+1)]=_
    rw [List.length_append]
  have start : C.H.a≤C.prefix.length+1 := by rw [←C.addr]; simp [Body.prefix]
  obtain ⟨D,e,head,body,keeps,archive,named,exp⟩ := open_suffix C T
    (emit_even C.H _ _ _) (emit_named C.H le_rfl start W) (shape ▸ v) m
  refine ⟨D,⟨e,head,body,keeps,archive,named⟩,?_⟩
  have addr : D.prefix.length=C.prefix.length+e := by
    have a := D.addr
    rw [head] at a
    change D.pre.length+1=C.H.a+e at a
    have ln : D.block.length=C.block.length := by rw [body,List.length_map]
    have old := C.addr
    simp only [Body.prefix,List.length_append,ln]
    omega
  have o : C.H.a≤C.prefix.length+1 := by
    rw [←C.addr]
    simp [Body.prefix]
  rw [shape,exp]
  simp only [T,emit_shift C.H le_rfl o,closed,head,emit_head_shift,
    addr,Nat.add_assoc,Nat.add_comm e 1]
  rw [show sh C.H.a e C.H.a=(C.H.shift e).a from if_neg (lt_irrefl _)]

end LogicUnity.CrossRepo.WideStemForest
