import LogicUnity.Lanes.AstraA2.Witness
import LogicUnity.Lanes.AstraA.Relocation

/-! The two relocation moves, retaining a prefix containing arbitrary even rows.
The local completion calculations generalize the proofs in AstraA.Relocation. -/
namespace LogicUnity.Lanes.AstraA2.PairMoves
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open Relocation

def RootSuitable (X : Pat) := ∀ r ∈ X, suitable r.1 = true → ∃ j, r = root j

private theorem prefix_root {X : Pat} (hx : RootSuitable X) {r : Entry} (hr : r ∈ base ++ X)
    (hs : suitable r.1 = true) : ∃ j, r = root j := by
  rcases List.mem_append.mp hr with h | h
  · simp [base] at h
    rcases h with rfl | rfl <;> contradiction
  · exact hx r h hs

private theorem fold_triv {q : Pat} (ks : List ℕ)
    (h : ∀ k ∈ ks, ∃ r, q[k]? = some r ∧ Triv q r) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) q = q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r,hr,ht⟩ := h k (by simp)
    rw [List.foldl_cons, fullcomp_triv hr ht]
    exact ih fun j hj => h j (by simp [hj])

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

theorem first_copy {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length + 1 = y) :
    copied (owner y X ++ [start y]) = some (owner y X ++ [oddLast y]) := by
  suffices hc : copied (owner y X ++ [] ++ [start y]) = some (owner y X ++ [] ++ [oddLast y]) by
    simpa only [List.append_nil] using hc
  apply copied_block (t := [2,y,y+1,y+2]) (l := 1) (pre := base ++ X) (blk := [root y]) (mid := [])
    (blk' := [oddLast y]) (by simp) hlen
  · change 1 = y+1-y; omega
  · simp [base]
  · simp [root, oddLast, optMap, ap, apEntry, fromEnd,
      show 2 < y by omega, show 2 ≠ y by omega, show y ≠ 0 by omega,
      show ¬ y ≤ 1 by omega, show y+1+(y+1)-y = y+2 by omega]

theorem first {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length + 1 = y)
    (hX : RootSuitable X) :
    M (owner y X ++ [start y]) = some (anchor y X ++ [longLast y]) := by
  let p := owner y X
  have hp : p.length = y := by simpa only [p, owner, List.length_append, List.length_singleton] using hlen
  have cp : copied (p ++ [start y]) = some (p ++ [oddLast y]) := first_copy hy hlen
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
  have rr : ∃ j, r = root j := hin.elim (fun h => prefix_root hX h hs') (fun h => ⟨y,h⟩)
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
    (hX : RootSuitable X) (ht : ∀ r ∈ tail, suitable r.1 = true →
      ∃ j, r = ([y,y+1,y+2,j,j+1],2)) :
    ∀ r ∈ copiedPrefix y X ++ tail, suitable r.1 = true → Triv (copiedPrefix y X ++ tail) r := by
  intro r hr hs
  rcases List.mem_append.1 hr with h | h
  · simp only [copiedPrefix, anchor, owner, List.mem_append, List.mem_singleton] at h
    rcases h with (((h | h) | h) | h)
    · obtain ⟨j, rfl⟩ := prefix_root hX (List.mem_append.2 h) hs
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

private theorem shift_suitable {y : ℕ} {X : Pat} (hX : RootSuitable X) :
    ∀ r ∈ X.map (shift y), suitable r.1 = true → ∃ j, r = ([y,y+1,y+2,j,j+1],2) := by
  intro r hr hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have hs' : suitable q.1 = true := by simpa [suitable,shift] using hs
  obtain ⟨j,rfl⟩ := hX _ hq hs'
  exact ⟨y+j,by simp [shift,root,Nat.add_assoc]⟩

theorem second_copy {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length+1 = y)
    (hb : ∀ r ∈ X, ∀ v ∈ r.1, v ≤ y) :
    copied (anchor y X ++ [longLast y]) = some (copiedPrefix y X ++ X.map (shift y)) := by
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

theorem second {y : ℕ} {X : Pat} (hy : 4 ≤ y) (hlen : (base ++ X).length+1 = y)
    (hX : RootSuitable X) (hb : ∀ r ∈ X, ∀ v ∈ r.1, v ≤ y) :
    M (anchor y X ++ [longLast y]) = some (copiedPrefix y X ++ X.map (shift y)) :=
  M_of_triv (second_copy hy hlen hb) (triv_after hlen hX (shift_suitable hX))

def history (n : ℕ) : Pat := [nodeRow 0 3,Named.fourth] ++ Named.pairs 5 n

private theorem pairs_info (i n : ℕ) (hi : 5 ≤ i) :
    (Named.pairs i n).length = 2*n ∧ RootSuitable (Named.pairs i n) ∧
    ∀ r ∈ Named.pairs i n, ∀ v ∈ r.1, v ≤ i+2*n := by
  induction n with
  | zero => simp [Named.pairs,RootSuitable]
  | succ n ih =>
    refine ⟨by simp [Named.pairs,Named.pair,ih.1]; omega,?_,?_⟩
    · intro r hr hs
      rcases List.mem_append.mp hr with hr | hr
      · exact ih.2.1 _ hr hs
      · simp only [Named.pair,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_,rfl⟩
        · simp [suitable] at hs
    · intro r hr v hv
      rcases List.mem_append.mp hr with hr | hr
      · have := ih.2.2 _ hr _ hv; omega
      · simp only [Named.pair,List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl <;> simp [nodeRow] at hv <;> omega

theorem history_info (n : ℕ) : (base ++ history n).length+1 = 5+2*n ∧ RootSuitable (history n) ∧
    ∀ r ∈ history n, ∀ v ∈ r.1, v ≤ 5+2*n := by
  obtain ⟨hl,hs,hb⟩ := pairs_info 5 n (by decide)
  refine ⟨by simp [history,hl,base]; omega,?_,?_⟩
  · intro r hr hu
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact ⟨3,rfl⟩
      · simp [Named.fourth,suitable] at hu
    · exact hs _ h hu
  · intro r hr v hv
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [Named.fourth,nodeRow] at hv <;> omega
    · exact hb r h v hv

private theorem case_after {p q : Pat} (hm : M p = some q) (hlen : p.length ≠ 2) (hk : kind p = .M) :
    Raw.case p = .M := by
  have cp : copied p ≠ none := by intro h; rw [M,h] at hm; contradiction
  simpa only [Raw.case,if_neg hlen,if_neg cp] using hk

/-- Both transient steps after a positive string of pairs, including every E child of BO. -/
theorem pair_moves (n : ℕ) :
    let y := 5+2*n
    let X := history n
    let p := Named.prefix4 ++ Named.pairs 5 (n+1)
    let q := anchor y X ++ [longLast y]
    let z := copiedPrefix y X ++ X.map (shift y)
    Raw.case p = .M ∧ M p = some q ∧ Raw.case q = .M ∧ M q = some z := by
  dsimp only
  let y := 5+2*n
  let X := history n
  obtain ⟨hl,hs,hb⟩ := history_info n
  have hy : 4 ≤ y := by dsimp [y]; omega
  have h1 := first hy hl hs
  have h2 := second hy hl hs hb
  have eq : Named.prefix4 ++ Named.pairs 5 (n+1) = owner y X ++ [start y] := by
    simp [history,X,Named.prefix4,Named.pairs,Named.pair,owner,root,nodeRow,start,y,List.append_assoc]
  rw [eq]
  refine ⟨case_after h1 ?_ ?_,h1,case_after h2 ?_ ?_,h2⟩
  · simp [owner,base]
  · rw [kind_concat (by simp [owner,base])]; rfl
  · simp [anchor,owner,base]
  · rw [kind_concat (by simp [anchor,owner,base])]; rfl

end LogicUnity.Lanes.AstraA2.PairMoves

#print axioms LogicUnity.Lanes.AstraA2.PairMoves.pair_moves
