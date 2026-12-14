import LogicUnity.CrossRepo.DeepRequestsPlacement
import LogicUnity.TrackA.RawMarkerM

/-! The copy request of a captured owner, for owners in either form (generated from
`DeepItemsCapture`). The copied block is the owner row and its list; the copy fixes
every frame the list names because those frames lie below the owner's parent
(`Owner.Capt`). At the destination the list is re-emitted lifted to the new depth. -/
namespace LogicUnity.CrossRepo.DeepRequests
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

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Owner.source_map
#print axioms LogicUnity.CrossRepo.DeepRequests.Owner.Request.raw
#print axioms LogicUnity.CrossRepo.DeepRequests.Owner.material_at
