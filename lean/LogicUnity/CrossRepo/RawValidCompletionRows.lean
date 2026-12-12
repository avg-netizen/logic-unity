import LogicUnity.CrossRepo.RawValidCompletionChain

/-! The rows inserted by completion preserve strict ordering, row
ownership, and the parity-dependent step rule. The later rows
are moved by a single increasing threshold shift. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

theorem fromEnd_pair (s : Row) (i j : ℕ) :
    fromEnd (s++[i,j]) 2=i ∧ fromEnd (s++[i,j]) 1=j := by
  have len : (s++[i,j]).length=s.length+2 := by simp
  have a : (s++[i,j]).length-2=s.length := by omega
  have b : (s++[i,j]).length-1=s.length+1 := by omega
  unfold fromEnd
  rw [a,b,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
  rw [List.getElem_append_right le_rfl,List.getElem_append_right (Nat.le_succ _)]
  simp

theorem row_split_last {i : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    r.1=r.1.take (r.1.length-2)++[i,i+1] := by
  have sz := v.nontrivial
  have a : r.1.length-2<r.1.length := by omega
  have b : r.1.length-1<r.1.length := by omega
  have e := List.take_append_drop (r.1.length-2) r.1
  have h : r.1.drop (r.1.length-2)=[i,i+1] := by
    have pen := v.own
    have last := v.next
    unfold fromEnd at pen last
    rw [List.getD_eq_getElem _ _ a] at pen
    rw [List.getD_eq_getElem _ _ b] at last
    rw [List.drop_eq_getElem_cons a,pen,show r.1.length-2+1=r.1.length-1 by omega]
    rw [List.drop_eq_getElem_cons b,last,show r.1.length-1+1=r.1.length by omega,List.drop_length]
  rw [h] at e
  exact e.symm

theorem suitable_size {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true) :
    r.1.length=2*r.2+1 ∧ 2≤r.2 := by
  have a : 3<r.1.length ∧ r.1.length%2=1 := by simpa [suitable] using suit
  rcases row.step with h|h|h
  · omega
  · omega
  · omega

def gapLo (r : Row×ℕ) : ℕ := r.1.getD (r.2-1) 0
def gapHi (r : Row×ℕ) : ℕ := r.1.getD r.2 0

theorem gap_bounds {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true) :
    gapLo r<gapHi r ∧ gapHi r < i ∧
      (∀ x∈r.1.take r.2,x≤gapLo r) ∧
      (∀ x∈(r.1.drop r.2).dropLast,gapHi r≤x ∧ x ≤ i) := by
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have a : r.2-1<r.1.length := by omega
  have b : r.2<r.1.length := by omega
  have c : r.1.length-2<r.1.length := by omega
  have hi : gapHi r=r.1[r.2] := List.getD_eq_getElem _ _ b
  have lo : gapLo r=r.1[r.2-1] := List.getD_eq_getElem _ _ a
  have atOwn : r.1[r.1.length-2]=i := by
    simpa only [fromEnd,List.getD_eq_getElem _ _ c] using row.own
  have bound := List.pairwise_iff_getElem.mp row.increasing
  have strict : gapHi r < i := by
    have k := bound r.2 (r.1.length-2) b c (by omega)
    omega
  refine ⟨by rw [lo,hi]; exact bound _ _ a b (by omega),strict,?_,?_⟩
  · intro x hx
    obtain ⟨j,h,e⟩ := List.getElem_of_mem hx
    rw [List.getElem_take] at e
    have jpre := h
    rw [List.length_take] at jpre
    rcases eq_or_lt_of_le (show j≤r.2-1 by omega) with eq|lt
    · rw [lo,←e]
      exact le_of_eq (by congr 1)
    · have k := bound j (r.2-1) (by omega) a lt
      omega
  · intro x hx
    obtain ⟨j,h,e⟩ := List.getElem_of_mem hx
    rw [List.getElem_dropLast,List.getElem_drop] at e
    have jpre := h
    rw [List.length_dropLast,List.length_drop] at jpre
    have low : gapHi r≤x := by
      cases j with
      | zero => simpa only [Nat.add_zero,hi] using e.le
      | succ j =>
        have k := bound r.2 (r.2+(j+1)) b (by omega) (by omega)
        omega
    have high : x ≤ i := by
      rcases eq_or_lt_of_le (show r.2+j≤r.1.length-2 by omega) with eq|lt
      · rw [←atOwn,←e]
        exact le_of_eq (by congr 1)
      · have k := bound (r.2+j) (r.1.length-2) (by omega) c lt
        omega
    exact ⟨low,high⟩

def completedCore (r : Row×ℕ) (T : Row) :=
  r.1.take r.2++T++(r.1.drop r.2).dropLast

theorem core_owned {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true) (T : Row) :
    ∃ L,completedCore r T=L++[i] := by
  let A := r.1.take (r.1.length-2)
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have fit : r.2≤A.length := by dsimp [A]; simp only [List.length_take]; omega
  have e : (r.1.drop r.2).dropLast=A.drop r.2++[i] := by
    have shape : r.1=A++[i,i+1] := row_split_last row
    conv_lhs => rw [shape]
    rw [List.drop_append_of_le_length fit,List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    rfl
  exact ⟨r.1.take r.2++T++A.drop r.2,by simp only [completedCore,e,List.append_assoc]⟩

theorem core_order {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true)
    {T : Row} (ord : Increasing T) (bin : ∀ x∈T,gapLo r<x ∧ x<gapHi r) :
    Increasing (completedCore r T) ∧ (∀ x∈completedCore r T,x ≤ i) ∧
       (completedCore r T).length=2*r.2+T.length := by
  obtain ⟨sz,l2⟩ := suitable_size row suit
  obtain ⟨inc,hi,pre,post⟩ := gap_bounds row suit
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨row.increasing.take,ord,?_⟩,
      row.increasing.drop.sublist (List.dropLast_sublist _),?_⟩
    · intro a ha b hb
      exact (pre a ha).trans_lt (bin b hb).1
    · intro a ha b hb
      rcases List.mem_append.mp ha with h|h
      · exact ((pre a h).trans_lt inc).trans_le (post b hb).1
      · exact (bin a h).2.trans_le (post b hb).1
  · intro x hx
    rcases List.mem_append.mp hx with a|b
    · rcases List.mem_append.mp a with f|t
      · have := pre x f; omega
      · have := bin x t; omega
    · exact (post x b).2
  · simp only [completedCore,List.length_append,List.length_take,List.length_dropLast,List.length_drop]
    omega

theorem completed_addresses (L : Row) (i k : ℕ) (pos : 0<k) :
    fromEnd ((L++[i])++List.range' (i+1) k) 2=i+k-1 ∧
      fromEnd ((L++[i])++List.range' (i+1) k) 1=i+k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simpa [List.append_assoc] using fromEnd_pair L i (i+1)
    | succ k =>
      rw [List.range'_concat,List.range'_concat]
      simp only [Nat.one_mul,List.append_assoc,List.singleton_append]
      have e := fromEnd_pair (L++([i]++List.range' (i+1) k)) (i+1+k) (i+1+(k+1))
      simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at e ⊢
      convert e using 2 <;> try omega

theorem completed_even {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true)
    {T : Row} (ord : Increasing T) (bin : ∀ x∈T,gapLo r<x ∧ x<gapHi r)
    (k : ℕ) (le : k≤T.length) (pos : 0<k) :
    RowAt (i+k-1) (completedCore r (T.take k)++List.range' (i+1) k,r.2+k) := by
  have b (x : ℕ) (hx : x∈T.take k) := bin x ((List.take_sublist ..).subset hx)
  obtain ⟨strict,bound,len⟩ := core_order row suit ord.take b
  obtain ⟨L,e⟩ := core_owned row suit (T.take k)
  have addr := completed_addresses L i k pos
  rw [←e] at addr
  have fit : (T.take k).length=k := by simp [List.length_take,le]
  have len' : (completedCore r (T.take k)++List.range' (i+1) k).length=2*(r.2+k) := by
    simp only [List.length_append,List.length_range',len,fit]
    omega
  have l2 := (suitable_size row suit).2
  refine ⟨List.pairwise_append.mpr ⟨strict,List.pairwise_lt_range' 1,?_⟩,?_,addr.1,?_,?_⟩
  · intro a ha b hb
    obtain ⟨j,lt,eq⟩ := List.mem_range'.mp hb
    have := bound a ha
    omega
  · change 3≤(completedCore r (T.take k)++List.range' (i+1) k).length
    omega
  · change fromEnd _ 1=i+k-1+1
    rw [addr.2]
    omega
  · change StepAllowed (completedCore r (T.take k)++List.range' (i+1) k).length (r.2+k)
    rw [len']
    exact Or.inr (Or.inr ⟨by omega,by omega,Or.inl rfl⟩)

theorem completed_odd {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true)
    {T : Row} (ord : Increasing T) (bin : ∀ x∈T,gapLo r<x ∧ x<gapHi r) :
    RowAt (i+T.length) (completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length) := by
  obtain ⟨strict,bound,len⟩ := core_order row suit ord bin
  obtain ⟨L,e⟩ := core_owned row suit T
  have addr := completed_addresses L i (T.length+1) (by omega)
  rw [←e] at addr
  have len' : (completedCore r T++List.range' (i+1) (T.length+1)).length=2*(r.2+T.length)+1 := by
    simp only [List.length_append,List.length_range',len]
    omega
  have l2 := (suitable_size row suit).2
  refine ⟨List.pairwise_append.mpr ⟨strict,List.pairwise_lt_range' 1,?_⟩,?_,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨j,lt,eq⟩ := List.mem_range'.mp hb
    have := bound a ha
    omega
  · change 3≤(completedCore r T++List.range' (i+1) (T.length+1)).length
    omega
  · change fromEnd _ 2=i+T.length
    exact addr.1.trans (by omega)
  · exact addr.2
  · change StepAllowed (completedCore r T++List.range' (i+1) (T.length+1)).length (r.2+T.length)
    rw [len']
    exact Or.inl ⟨by omega,rfl⟩

def bump (i u x : ℕ) := if i<x then x+u else x
def laterRow (i u : ℕ) (r : Row×ℕ) := (r.1.map (bump i u),r.2)

theorem bump_increasing (i u : ℕ) : StrictMono (bump i u) := by
  intro a b ab
  unfold bump
  split <;> split <;> omega

theorem laterRow_at {j : ℕ} {r : Row×ℕ} (row : RowAt j r) {i u : ℕ} (pre : i<j) :
    RowAt (j+u) (laterRow i u r) := by
  have pair := row_split_last row
  have e : (laterRow i u r).1=
      (r.1.take (r.1.length-2)).map (bump i u)++[j+u,j+u+1] := by
    change r.1.map (bump i u)=_
    conv_lhs => rw [pair]
    simp only [List.map_append,List.map_cons,List.map_nil]
    unfold bump
    rw [if_pos pre,if_pos (show i<j+1 by omega)]
    rw [show j+1+u=j+u+1 by omega]
  have addr := fromEnd_pair ((r.1.take (r.1.length-2)).map (bump i u)) (j+u) (j+u+1)
  rw [←e] at addr
  exact ⟨List.pairwise_map.mpr (row.increasing.imp (fun h=>bump_increasing i u h)),
    by simpa [laterRow] using row.nontrivial,addr.1,addr.2,by simpa [laterRow] using row.step⟩

end LogicUnity.CrossRepo.RawBLPWellFormed
