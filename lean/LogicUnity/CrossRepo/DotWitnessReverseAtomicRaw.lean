import LogicUnity.CrossRepo.RawValidCompletion

namespace LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw

open LogicUnity.TrackA.Raw RawBLPWellFormed

def evenFaces (r : Row×ℕ) (i : ℕ) (T : Row) : Pat :=
  (List.range T.length).map (fun k =>
    (completedCore r (T.take (k+1)) ++ List.range' (i+1) (k+1),r.2+k+1))

def oddFace (r : Row×ℕ) (i : ℕ) (T : Row) : Row×ℕ :=
  (completedCore r T ++ List.range' (i+1) (T.length+1), r.2+T.length)

@[simp] theorem faces_length (r : Row×ℕ) (i : ℕ) (T : Row) :
    (evenFaces r i T).length=T.length := by simp [evenFaces]

theorem block_split (r : Row×ℕ) (i : ℕ) (T : Row) :
    compBlock r i T = evenFaces r i T ++ [oddFace r i T] := rfl

private theorem even_snoc (r : Row×ℕ) (i x : ℕ) (T : Row) :
    evenFaces r i (T++[x]) = evenFaces r i T ++
      [(completedCore r (T++[x])++List.range' (i+1) (T.length+1),r.2+T.length+1)] := by
  unfold evenFaces
  simp only [List.length_append,List.length_singleton,List.range_succ,List.map_append,
    List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k K
    rw [List.take_append_of_le_length (by have := List.mem_range.mp K; omega)]
  · rw [List.take_of_length_le (show (T++[x]).length ≤ T.length+1 by simp)]

private theorem new_core (r : Row×ℕ) (i x : ℕ) (T : Row) (L : r.2≤r.1.length) :
    completedCore (oddFace r i T) [x] =
      completedCore r (T++[x]) ++ List.range' (i+1) T.length := by
  let pre := r.1.take r.2 ++ T
  let tail := (r.1.drop r.2).dropLast
  let fresh := List.range' (i+1) (T.length+1)
  have E : pre.length=r.2+T.length := by simp [pre,List.length_take,Nat.min_eq_left L]
  have N : fresh ≠ [] := by
    intro Q
    have n := congrArg List.length Q
    simp [fresh] at n
  have F : fresh.dropLast = List.range' (i+1) T.length := by
    unfold fresh
    rw [List.range'_concat]
    simp
  have Row : (oddFace r i T).1 = pre ++ (tail ++ fresh) := by
    simp only [oddFace,completedCore,pre,tail,fresh,List.append_assoc]
  unfold completedCore
  rw [Row]
  change (pre++(tail++fresh)).take (r.2+T.length) ++ [x] ++
    ((pre++(tail++fresh)).drop (r.2+T.length)).dropLast =
    r.1.take r.2 ++ (T++[x]) ++ tail ++ List.range' (i+1) T.length
  rw [←E,List.take_left,List.drop_append_length,List.dropLast_append_of_ne_nil N,F]
  simp only [pre,List.append_assoc]

private theorem append_range (i n k : ℕ) :
    List.range' (i+1) n ++ List.range' (i+n+1) k = List.range' (i+1) (n+k) := by
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    (List.range'_append (s:=i+1) (m:=n) (n:=k) (step:=1))

/-- Appending one requested input is exactly one literal singleton
insertion into the previous odd face. All earlier emitted even faces
are left untouched. -/
theorem block_snoc (r : Row×ℕ) (i x : ℕ) (T : Row) (L : r.2≤r.1.length) :
    compBlock r i (T++[x]) = evenFaces r i T ++ compBlock (oddFace r i T) (i+T.length) [x] := by
  rw [block_split,even_snoc,block_split]
  rw [List.append_assoc]
  congr 1
  have E := new_core r i x T L
  unfold evenFaces oddFace
  simp only [List.length_singleton,List.range_one,List.map_cons,List.map_nil,List.take_succ_cons,
    List.take_zero,List.length_append,List.singleton_append,Nat.zero_add]
  -- Rewrite the same row body twice before concatenating the owner ranges.
  change [(completedCore r (T++[x]) ++ List.range' (i+1) (T.length+1),r.2+T.length+1),
      (completedCore r (T++[x]) ++ List.range' (i+1) (T.length+1+1),r.2+(T.length+1))] =
    [(completedCore (oddFace r i T) [x] ++ List.range' (i+T.length+1) 1,
        r.2+T.length+0+1),
      (completedCore (oddFace r i T) [x] ++ List.range' (i+T.length+1) 2,r.2+T.length+1)]
  rw [E,List.append_assoc,List.append_assoc,append_range,append_range]
  simp [Nat.add_assoc]

theorem laterRow_snoc (i n : ℕ) (r : Row×ℕ) :
    laterRow (i+n) 1 (laterRow i n r) = laterRow i (n+1) r := by
  unfold laterRow
  simp only [List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp_apply]
  unfold bump
  by_cases C : i<x
  · simp only [C,if_true]
    rw [if_pos (by omega : i+n<x+n)]
    omega
  · simp only [C,if_false]
    rw [if_neg (by omega : ¬ i+n<x)]

/-- Spliced tail addresses agree with applying one insertion at a time.
This theorem needs no chart or witness assumptions. -/
theorem splice_snoc (B D : Pat) (r : Row×ℕ) (i x : ℕ) (T : Row) (L : r.2≤r.1.length) :
    B ++ compBlock r i (T++[x]) ++ (D.map (laterRow i (T++[x]).length)) =
    (B ++ evenFaces r i T) ++ compBlock (oddFace r i T) (i+T.length) [x] ++
      ((D.map (laterRow i T.length)).map (laterRow (i+T.length) 1)) := by
  rw [block_snoc r i x T L]
  simp only [List.map_map,List.length_append,List.length_singleton,List.append_assoc]
  have F : (laterRow (i+T.length) 1 ∘ laterRow i T.length) = laterRow i (T.length+1) := by
    funext row
    exact laterRow_snoc i T.length row
  rw [F]

#print axioms block_snoc
#print axioms splice_snoc

end LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw

