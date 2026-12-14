import LogicUnity.CrossRepo.ForeignItemsEncoding

namespace LogicUnity.CrossRepo.ForeignItems
open LogicUnity.Lanes.AstraA3
open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- A materialized ordinary node, including the copied owner's complete item word. -/
def material (i : Items) (p j : ℕ) := nodeRow p j :: i.word.emit ⟨j,p,0,0⟩ (j+1)

theorem Cursor.read_material (c : Cursor) (k : Term z) (i : Term z.under) :
    c.read (.node k i) = c.read k ++
      nodeRow c.e.p (c.addr k.word) :: i.word.emit ⟨c.addr k.word,c.e.p,0,0⟩ (c.addr k.word+1) := by
  simp [read_eq,Term.word,Word.join,Word.headed,addr,Tag.row,Tag.down,List.append_assoc]

namespace Owner

def cut (o : Owner) (i : Items) := o.cursor.addr i.word

theorem cut_eq (o : Owner) (i : Items) : o.cut i = o.idx+1+i.word.size := by
  rw [cut,Cursor.addr,o.start]

theorem lt_cut (o : Owner) (i : Items) : o.idx < o.cut i := by rw [o.cut_eq]; omega

theorem read_source (o : Owner) (i : Items) :
    o.cursor.read i = (base ++ o.before) ++ material i o.parent o.idx := by
  rw [Cursor.read_eq,o.start]; simp [cursor,Cursor.front,material,List.append_assoc]

theorem source_cover (o : Owner) (i : Items) :
    ∀ row ∈ material i o.parent o.idx, ∀ v ∈ row.1,
      v ≤ o.cut i ∧ (v ≤ o.parent ∨ o.idx ≤ v) := by
  have hxy : o.parent < o.idx := o.lt
  have hx := o.ge
  rw [cut_eq]
  let A := fun v => v ≤ o.idx+1+i.word.size ∧ (v ≤ o.parent ∨ o.idx ≤ v)
  have ha : A o.idx := by dsimp [A]; omega
  have hp : A o.parent := by dsimp [A]; omega
  have h0 : A 0 := by dsimp [A]; omega
  have h1 : A 1 := by dsimp [A]; omega
  have h2 : A 2 := by dsimp [A]; omega
  intro row hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact Tag.row_all .node (⟨o.parent,0,0,0⟩ : Regs) o.idx h0 h1 h2
      ⟨hp,h0,h0,h0⟩ ha (by omega)
  · exact i.word.cover h0 h1 h2 _ _ ⟨ha,hp,h0,h0⟩ (fun _ hl hu => ⟨hu,Or.inr (by omega)⟩) _ hr

theorem source_map (o : Owner) (i : Items) {p j : ℕ} (hp : p ≠ 0) (hj : o.idx ≤ j) :
    (material i o.parent o.idx).map (mapRow (sub o.parent p (j-o.idx))) = material i p j := by
  let ψ := sub o.parent p (j-o.idx)
  have hs : Shift ψ o.idx (j-o.idx) := shift_sub o.ge hp o.lt
  have x : ψ o.parent = p := by simp [ψ,sub]
  have y : ψ o.idx = j := (hs.ge _ le_rfl).trans (by omega)
  have e : (⟨o.idx,o.parent,0,0⟩ : Regs).map ψ = ⟨j,p,0,0⟩ := by simp [Regs.map,y,x,hs.z0]
  change (nodeRow o.parent o.idx :: _).map (mapRow ψ) = _
  rw [List.map_cons,mapRow_nodeRow hs le_rfl,i.word.map hs _ _ (by omega),e,x]
  simp only [material,show o.idx+(j-o.idx) = j by omega,
    show o.idx+1+(j-o.idx) = j+1 by omega]

/-- The three heads all capture the same owner but materialize it under different parents. -/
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

theorem Owner.Request.raw {o : Owner} {i : Items} (r : o.Request i) {P : Pat} (mid : Pat)
    (hP : P = (base ++ o.before) ++ material i o.parent o.idx ++ mid) :
    CopyStep (P ++ [r.row]) (P ++ material i r.dst r.index) := by
  have hy := o.lt_cut i
  have hx := o.ge
  have hxy : o.parent < o.idx := o.lt
  have hlen : r.row.2+2 ≤ r.row.1.length := by cases r <;> simp [Owner.Request.row]
  have lo : fromEnd r.row.1 (r.row.2+2) = o.idx := by cases r <;> rfl
  have hi : fromEnd r.row.1 (r.row.2+1) = o.cut i := by cases r <;> rfl
  have hmap : optMap (fun z : Row × ℕ => (ap z.1 r.row.1 r.row.2).map (fun s => (s,z.2)))
      (material i o.parent o.idx) = some (material i r.dst r.index) := by
    have dst : r.dst ≠ 0 := by cases r <;> simp only [Owner.Request.dst] <;> omega
    have idx : o.idx ≤ r.index := by cases r <;> simp only [Owner.Request.index] <;> omega
    rw [← o.source_map i dst idx]
    apply optMap_eq_map
    intro z hz
    rw [ap_of_entries (by rw [lo]; omega) (fun v hv => r.entry (o.source_cover i _ hz _ hv))]
    rfl
  have cp : copied (P ++ [r.row]) = some (P ++ material i r.dst r.index) := by
    rw [hP]
    apply copied_block hlen (by rw [lo]; rfl) _ (by simp [base]; omega) hmap
    rw [hi,lo,o.cut_eq]
    simp [material,i.word.len]; omega
  refine ⟨?_,cp⟩
  have plen : 2 ≤ P.length := by simp [hP,base]
  rw [Raw.case,if_neg (by simp; omega),cp,if_neg (Option.some_ne_none _),kind_concat (by omega)]
  cases r <;> simp [Owner.Request.row,show o.parent ≠ 0 by omega]

end LogicUnity.CrossRepo.ForeignItems

#print axioms LogicUnity.CrossRepo.ForeignItems.Owner.source_map
#print axioms LogicUnity.CrossRepo.ForeignItems.Owner.Request.raw

