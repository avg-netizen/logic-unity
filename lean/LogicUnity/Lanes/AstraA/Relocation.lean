import LogicUnity.TrackA.RawRank3

/-! The three transient moves of LU-A-E6. The prefix need only be a list of node rows
with the usual entry bound; depth-first placement is unnecessary for these moves. -/

namespace LogicUnity.Lanes.AstraA.Relocation
open LogicUnity.TrackA LogicUnity.TrackA.Raw

abbrev Entry := Row × ℕ
def root (j : ℕ) : Entry := ([0,1,2,j,j+1],2)
def child (p j : ℕ) : Entry := ([0,1,2,p,j,j+1],3)
def start (y : ℕ) : Entry := ([2,y,y+1,y+2],1)
def oddLast (y : ℕ) : Entry := ([0,1,y,y+1,y+2],2)
def longLast (y : ℕ) : Entry := ([0,1,2,y,y+1,y+2,y+3],3)
def unitRow (y : ℕ) : Entry := ([y,y+1,y+2,y+3],1)
def shift (y : ℕ) (r : Entry) : Entry := (r.1.map (y + ·), r.2)
def owner (y : ℕ) (X : Pat) : Pat := (base ++ X) ++ [root y]
def anchor (y : ℕ) (X : Pat) : Pat := owner y X ++ [child y (y+1)]
def copiedPrefix (y : ℕ) (X : Pat) : Pat := anchor y X ++ [unitRow y]

def Nodes (X : Pat) := ∀ r ∈ X, ∃ a j, r = nodeRow a j

private theorem fold_triv {q : Pat} (ks : List ℕ)
    (h : ∀ k ∈ ks, ∃ r, q[k]? = some r ∧ Triv q r) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) q = q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r,hr,ht⟩ := h k (by simp)
    rw [List.foldl_cons, fullcomp_triv hr ht]
    exact ih fun j hj => h j (by simp [hj])

private theorem suitable_node {r : Entry} {a j : ℕ} (hr : r = nodeRow a j)
    (hs : suitable r.1 = true) : r = root j := by
  subst r
  by_cases h : a = 0
  · simp [nodeRow, h, root]
  · simp [nodeRow, h, suitable] at hs

private theorem root_or_unsuitable {X : Pat} (hX : Nodes X) {r : Entry} (hr : r ∈ base ++ X)
    (hs : suitable r.1 = true) : ∃ j, r = root j := by
  rcases List.mem_append.1 hr with hr | hr
  · simp [base] at hr
    rcases hr with rfl | rfl <;> contradiction
  · obtain ⟨a,j,e⟩ := hX r hr
    exact ⟨j,suitable_node e hs⟩

private theorem odd_comp {y : ℕ} (hy : 4 ≤ y) (X : Pat) (hlen : (base ++ X).length + 1 = y) :
    fullcomp (owner y X ++ [oddLast y]) (y+1) = anchor y X ++ [longLast y] := by
  let p := owner y X
  have hp : p.length = y := by simpa only [p, owner, List.length_append, List.length_singleton] using hlen
  have last : (p ++ [oddLast y])[y]? = some (oddLast y) := by rw [← hp]; simp [hp]
  have prev : ((p ++ [oddLast y]).getD (y-1) ([],0)) = root y := by
    change (((base ++ X) ++ [root y]) ++ _).getD _ _ = _
    rw [List.append_assoc]
    exact getD_len _ _ _ _ (by omega)
  have two : ((p ++ [oddLast y]).getD 1 ([],0)) = ([0,1,2,3],1) := by
    simp only [p, owner, List.append_assoc]; rfl
  have ch : chainXs (p ++ [oddLast y]) 1 y y = [y,2,1] := by
    obtain ⟨k,eq⟩ : ∃ k, y = k+2 := ⟨y-2, by omega⟩
    conv_lhs => arg 3; rw [eq]
    rw [chainXs, if_pos (by omega), prev]
    change y :: chainXs _ 1 (k+1) 2 = _
    rw [chainXs, if_pos (by decide)]
    change y :: 2 :: chainXs _ 1 k (fromEnd ((p ++ [oddLast y]).getD 1 ([],0)).1 3) = _
    rw [two]
    exact congrArg (fun xs => y :: 2 :: xs) (chainXs_stop _ (lt_irrefl 1) k)
  change fullcomp (p ++ [oddLast y]) (y+1) = _
  simp only [fullcomp, Nat.add_sub_cancel, last]
  change comp (p ++ [oddLast y]) (y+1) ((chainXs _ 1 y y).drop 1).dropLast = _
  rw [ch]
  change comp (p ++ [oddLast y]) (y+1) [2] = _
  simp only [comp, Nat.add_sub_cancel, last, List.insertionSort]
  have tk : (p ++ [oddLast y]).take y = p := by rw [← hp]; simp
  have dr : (p ++ [oddLast y]).drop (y+1) = [] := by rw [← hp]; simp
  change (p ++ [oddLast y]).take y ++ [child y (y+1)] ++ [longLast y] ++
    ((p ++ [oddLast y]).drop (y+1)).map _ = _
  rw [tk, dr]
  simp [anchor,p]

theorem first {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length + 1 = y)
    (hX : Nodes X) :
    M (owner y X ++ [start y]) = some (anchor y X ++ [longLast y]) := by
  let p := owner y X
  have hp : p.length = y := by simpa only [p, owner, List.length_append, List.length_singleton] using hlen
  have cp : copied (p ++ [start y]) = some (p ++ [oddLast y]) := by
    suffices hc : copied (owner y X ++ [] ++ [start y]) = some (owner y X ++ [] ++ [oddLast y]) by
      simpa only [List.append_nil] using hc
    apply copied_block (t := [2,y,y+1,y+2]) (l := 1) (pre := base ++ X) (blk := [root y]) (mid := [])
      (blk' := [oddLast y]) (by simp) hlen
    · change 1 = y+1-y; omega
    · simp [base]
    · simp [root, oddLast, optMap, ap, apEntry, fromEnd,
        show 2 < y by omega, show 2 ≠ y by omega, show y ≠ 0 by omega,
        show ¬ y ≤ 1 by omega, show y+1+(y+1)-y = y+2 by omega]
  have hc : fullcomp (p ++ [oddLast y]) (y+1) = anchor y X ++ [longLast y] := odd_comp hy X hlen
  change M (p ++ [start y]) = _
  unfold M
  rw [cp]
  change some (((List.range (p ++ [oddLast y]).length).reverse.filter _).foldl _ _) = _
  rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append]
  change some ((((p.length :: (List.range p.length).reverse).filter _).foldl _ _)) = _
  have hs : suitable (((p ++ [oddLast y]).getD p.length ([],0)).1) = true := by simp [oddLast, suitable]
  rw [hp] at hs
  simp only [hp, List.filter_cons, hs, if_true, List.foldl_cons, hc]
  congr 1
  apply fold_triv
  intro k hk
  rw [List.mem_filter, List.mem_reverse, List.mem_range] at hk
  have hk' : k < p.length := hp ▸ hk.1
  let r := p[k]
  have hr : r ∈ p := List.getElem_mem ..
  have he : (p ++ [oddLast y]).getD k ([],0) = r := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk', List.getElem?_eq_getElem hk', r]
  have hs' : suitable r.1 = true := he ▸ hk.2
  have hin : r ∈ base ++ X ∨ r = root y := by simpa [p, owner, or_assoc] using hr
  have rr : ∃ j, r = root j := hin.elim (fun h => root_or_unsuitable hX h hs') (fun h => ⟨y,h⟩)
  obtain ⟨j, hj⟩ := rr
  refine ⟨r, ?_, ?_⟩
  · change ((p ++ _) ++ _)[k]? = some r
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hk',
      List.getElem?_eq_getElem hk']
  · rw [hj]
    apply triv_root
    simp only [anchor, owner, List.append_assoc]; rfl

private theorem shift_entry {y v : ℕ} (hy : 4 ≤ y) (hv : v ≤ y) :
    apEntry (longLast y).1 3 v = some (y + v) := by
  rcases v with _ | _ | v
  · simp [apEntry, longLast, fromEnd]
  · simp [apEntry, longLast, fromEnd, show ¬ y < 1 by omega]
  · simp [apEntry, longLast, fromEnd, show ¬ y < v + 2 by omega]
    omega

private theorem triv_after {y : ℕ} {X tail : Pat} (hlen : (base ++ X).length + 1 = y)
    (hX : Nodes X) (ht : ∀ r ∈ tail, suitable r.1 = true →
      ∃ j, r = ([y,y+1,y+2,j,j+1],2)) :
    ∀ r ∈ copiedPrefix y X ++ tail, suitable r.1 = true → Triv (copiedPrefix y X ++ tail) r := by
  intro r hr hs
  rcases List.mem_append.1 hr with h | h
  · simp only [copiedPrefix, anchor, owner, List.mem_append, List.mem_singleton] at h
    rcases h with (((h | h) | h) | h)
    · obtain ⟨j, rfl⟩ := root_or_unsuitable hX (List.mem_append.2 h) hs
      apply triv_root
      simp only [copiedPrefix, anchor, owner, List.append_assoc]; rfl
    · subst r
      apply triv_root
      simp only [copiedPrefix, anchor, owner, List.append_assoc]; rfl
    · subst r; simp [child,suitable] at hs
    · subst r; simp [unitRow,suitable] at hs
  · obtain ⟨j,rfl⟩ := ht _ h hs
    apply triv_T _ (by omega)
    simp only [copiedPrefix, List.append_assoc]
    apply getD_len
    simp only [anchor, owner, List.length_append, List.length_singleton] at *
    omega

private theorem shift_suitable {y : ℕ} {X : Pat} (hX : Nodes X) :
    ∀ r ∈ X.map (shift y), suitable r.1 = true → ∃ j, r = ([y,y+1,y+2,j,j+1],2) := by
  intro r hr hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  obtain ⟨a,j,rfl⟩ := hX q hq
  by_cases h : a = 0
  · exact ⟨y+j, by simp [h,nodeRow,shift,Nat.add_assoc]⟩
  · simp [shift, nodeRow, h, suitable] at hs

theorem second {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length+1 = y)
    (hX : Nodes X) (hb : ∀ r ∈ X, ∀ v ∈ r.1, v ≤ y) :
    M (anchor y X ++ [longLast y]) = some (copiedPrefix y X ++ X.map (shift y)) := by
  apply M_of_triv _ (triv_after hlen hX (shift_suitable hX))
  let pre : Pat := [([0,1,2],1)]
  let B : Pat := ([0,1,2,3],1) :: X
  let mid := [root y, child y (y+1)]
  have hm : optMap (fun r : Entry => (ap r.1 (longLast y).1 3).map (fun s => (s,r.2))) B
      = some (B.map (shift y)) := by
    apply optMap_eq_map
    intro r hr
    rw [ap_of_entries (g := (y + ·)) (by simp [longLast,fromEnd]) (fun v hv => shift_entry hy ?_)]
    · rfl
    · rcases List.mem_cons.1 hr with rfl | h
      · simp at hv; omega
      · exact hb r h v hv
  have hc := copied_block (pre := pre) (blk := B) (mid := mid) (t := (longLast y).1) (l := 3)
    (by simp [longLast]) (by rfl)
    (by change X.length+1 = y-2; simp [base] at hlen; omega)
    (by simp [pre,B,mid]) hm
  simpa [pre,B,mid,anchor,copiedPrefix,owner,unitRow,longLast,shift,base,List.append_assoc] using hc

/-- Restore the head triple of the last shifted row to the base. -/
def restore (y a j : ℕ) : Entry := child (if a = 0 then y+2 else y+a) (y+j)

private theorem copy_last {y a j : ℕ} (hy : 4 ≤ y) (hj : 3 ≤ j) (ha : a = 0 ∨ 3 ≤ a) :
    ap (child y (y+1)).1 (shift y (nodeRow a j)).1 (shift y (nodeRow a j)).2 =
      some (restore y a j).1 := by
  rcases ha with rfl | ha
  · simp [child, shift, nodeRow, restore, ap, apEntry, fromEnd, optMap,
      show y ≠ 0 by omega,
      show 0 < y by omega, show 1 < y by omega, show 2 < y by omega, Nat.add_assoc]
    omega
  · simp [child, shift, nodeRow, restore, ap, apEntry, fromEnd, optMap,
      show a ≠ 0 by omega, show y ≠ 0 by omega,
      show 0 < y by omega, show 1 < y by omega, show 2 < y by omega, Nat.add_assoc]
    omega

theorem third {y a j : ℕ} {X Y : Pat} (hy : 4 ≤ y) (hj : 3 ≤ j) (ha : a = 0 ∨ 3 ≤ a)
    (hlen : (base ++ X).length+1 = y) (hX : Nodes X) (hY : Nodes Y) :
    M (copiedPrefix y X ++ Y.map (shift y) ++ [shift y (nodeRow a j)]) =
    some (copiedPrefix y X ++ (Y.map (shift y) ++ [restore y a j])) := by
  apply M_of_triv _ (triv_after hlen hX ?_)
  · let mid := [unitRow y] ++ Y.map (shift y)
    let t := shift y (nodeRow a j)
    have eA : fromEnd t.1 (t.2+2) = y+1 := by
      by_cases h : a = 0 <;> simp [t, fromEnd, nodeRow, h, shift]
    have eB : fromEnd t.1 (t.2+1) = y+2 := by
      by_cases h : a = 0 <;> simp [t, fromEnd, nodeRow, h, shift]
    have hlen' : (owner y X).length = y := by simpa only [owner,List.length_append,List.length_singleton] using hlen
    have hc := copied_block (pre := owner y X) (blk := [child y (y+1)]) (mid := mid)
      (t := t.1) (l := t.2) (blk' := [restore y a j])
      (by by_cases h : a = 0 <;> simp [t,nodeRow,h,shift])
      (by rw [eA,hlen']) (by rw [eA,eB]; simp) (by simp [hlen']; omega)
      (by simp only [optMap, t, copy_last hy hj ha, Option.map_some]; rfl)
    simpa only [mid,t,copiedPrefix,anchor,List.append_assoc,List.cons_append,List.nil_append] using hc
  · intro r hr hs
    rcases List.mem_append.1 hr with h | h
    · exact shift_suitable hY r h hs
    · obtain rfl := List.mem_singleton.1 h
      simp [restore,child,suitable] at hs

private theorem case_of_move {p q : Pat} (hm : M p = some q)
    (hn : p.length ≠ 2) (hk : kind p = .M) : Raw.case p = .M := by
  have cp : copied p ≠ none := by intro he; simp [M,he] at hm
  simpa only [Raw.case, if_neg hn, if_neg cp] using hk

private theorem nodes_enc : ∀ (f : F) (p i : ℕ), Nodes (enc f p i)
  | .nil, _, _ => by simp [Nodes, enc]
  | .snoc u v, p, i => by
    rintro r hr
    simp only [enc, List.mem_append, List.mem_cons] at hr
    rcases hr with h | h | h
    · exact nodes_enc u p i r h
    · exact ⟨_,_,h⟩
    · exact nodes_enc v _ _ r h

private theorem enc_tail : ∀ (f : F), f ≠ .nil → ∀ (p i : ℕ), 3 ≤ i → (p = 0 ∨ 3 ≤ p) →
    ∃ Y a j, enc f p i = Y ++ [nodeRow a j] ∧ j+1 = i+size f ∧ 3 ≤ j ∧ (a = 0 ∨ 3 ≤ a)
  | .nil, hn, _, _, _, _ => absurd rfl hn
  | .snoc u .nil, _, p, i, hi, hp => by
    exact ⟨enc u p i,p,i+size u,by simp [enc],by simp [size]; omega,by omega,hp⟩
  | .snoc u (.snoc v w), _, p, i, hi, _ => by
    let k := F.snoc v w
    obtain ⟨Y,a,j,e,len,hj,ha⟩ := enc_tail (.snoc v w) (by simp) (i+size u) (i+size u+1)
      (by omega) (Or.inr (by omega))
    exact ⟨enc u p i ++ nodeRow p (i+size u) :: Y,a,j,by
      rw [enc, e]; simp,by simp only [size] at *; omega,hj,ha⟩

/-- For any nonempty forest f preceding a final root y, factor its row list as Y [N(a,j)].
The three literal M steps have the endpoints of relocate.predicted_end. -/
theorem relocation (f : F) (hn : f ≠ .nil) :
    let X := enc f 0 3
    let y := 3 + size f
    ∃ (Y : Pat) (a j : ℕ), X = Y ++ [nodeRow a j] ∧ j+1 = y ∧
      let p := owner y X ++ [start y]
      let q := anchor y X ++ [longLast y]
      let r := copiedPrefix y X ++ X.map (shift y)
      let z := copiedPrefix y X ++ (Y.map (shift y) ++ [restore y a j])
      Raw.case p = .M ∧ M p = some q ∧ Raw.case q = .M ∧ M q = some r ∧
        Raw.case r = .M ∧ M r = some z ∧ Raw.case z = .limit := by
  let X := enc f 0 3
  let y := 3 + size f
  obtain ⟨Y,a,j,e,hj,h3,ha⟩ := enc_tail f hn 0 3 le_rfl (Or.inl rfl)
  refine ⟨Y,a,j,e,hj,?_⟩
  have hy : 4 ≤ y := by dsimp [y]; omega
  have hl : (base ++ X).length+1 = y := by simp [base,X,y,length_enc]; omega
  have hX := nodes_enc f 0 3
  have hY : Nodes Y := fun r hr => hX r (e ▸ List.mem_append_left _ hr)
  have h0 := first hy hl hX
  have h1 := second hy hl hX (enc_le (by omega) f 0 3 (by omega) le_rfl)
  have h2 := third (a := a) hy h3 ha hl hX hY
  have et : X.map (shift y) = Y.map (shift y) ++ [shift y (nodeRow a j)] := by
    simp [X,e]
  change M (anchor y X ++ [longLast y]) = some (copiedPrefix y X ++ X.map (shift y)) at h1
  rw [et, ← List.append_assoc] at h1
  change Raw.case _ = .M ∧ M _ = _ ∧ Raw.case _ = .M ∧ M _ = _ ∧
    Raw.case (copiedPrefix y X ++ X.map (shift y)) = .M ∧ M _ = _ ∧ Raw.case _ = .limit
  rw [et, ← List.append_assoc]
  refine ⟨case_of_move h0 ?_ ?_, h0, case_of_move h1 ?_ ?_, h1, case_of_move h2 ?_ ?_, h2, ?_⟩
  · simp [owner,base]
  · rw [kind_concat (by simp [owner, base])]
    simp [start]
  · simp [anchor,owner,base]
  · rw [kind_concat (by simp [anchor,owner,base])]
    simp [longLast]
  · simp [copiedPrefix,anchor,owner,base]
  · rw [kind_concat (by simp [copiedPrefix,anchor,owner,base])]
    by_cases h : a = 0 <;> simp [shift,nodeRow,h,show y ≠ 0 by omega]
  · have hz : copiedPrefix y X ++ (Y.map (shift y) ++ [restore y a j]) =
        base ++ ((X ++ [root y,child y (y+1),unitRow y]) ++ Y.map (shift y)) ++
          [nodeRow (if a = 0 then y+2 else y+a) (y+j)] := by
      have hp : (if a = 0 then y+2 else y+a) ≠ 0 := by split <;> omega
      simp [copiedPrefix,anchor,owner,restore,nodeRow,hp,child,List.append_assoc]
    rw [hz,case_node]
    have hp : (if a = 0 then y+2 else y+a) ≠ 0 := by split <;> omega
    rw [if_neg hp]

end LogicUnity.Lanes.AstraA.Relocation

#print axioms LogicUnity.Lanes.AstraA.Relocation.relocation
