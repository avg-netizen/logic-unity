import LogicUnity.CrossRepo.ReflectionDiagramWindowCall
import LogicUnity.CrossRepo.RawSingleCompletion
import LogicUnity.TrackA.RawTransfer

/-! A literal completion of unbounded width. A spine and a single
transient caller have one nontrivial new completion. Its inserted
names are exactly the old spine between the base and the caller. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6

def spineRow (j : ℕ) : Row × ℕ := nodeRow (if j = 3 then 0 else j-1) j

def spine (k : ℕ) : Pat := base ++ (List.range' 3 (k-2)).map spineRow

theorem spine_length {k : ℕ} (hk : 3 ≤ k) : (spine k).length = k := by
  simp only [spine,base,List.length_append,List.length_map,List.length_range',
    List.length_cons,List.length_nil]
  omega

theorem spine_row {k j : ℕ} (hj : 3 ≤ j) (jk : j ≤ k) :
    (spine k).getD (j-1) ([],0) = spineRow j := by
  have h : j-1 < (spine k).length := by rw [spine_length (hj.trans jk)]; omega
  rw [List.getD_eq_getElem _ _ h]
  simp only [spine]
  rw [List.getElem_append_right (by simp [base]; omega)]
  simp only [base,List.length_cons,List.length_nil,List.getElem_map,List.getElem_range',Nat.one_mul]
  congr 1
  omega

theorem spine_predecessor {k j : ℕ} (_hk : 3 ≤ k) (hj : 2 ≤ j) (jk : j ≤ k) :
    fromEnd ((spine k).getD (j-1) ([],0)).1 3 = j-1 := by
  by_cases h : j = 2
  · subst j
    rfl
  have hj' : 3 ≤ j := by omega
  rw [spine_row hj' jk]
  by_cases r : j = 3
  · subst j
    rfl
  have nz : j-1 ≠ 0 := by omega
  simp [spineRow,r,nodeRow,nz,fromEnd]

theorem spine_predecessor_append {k j : ℕ} (Q : Pat) (hk : 3 ≤ k)
    (hj : 2 ≤ j) (jk : j ≤ k) :
    fromEnd (((spine k) ++ Q).getD (j-1) ([],0)).1 3 = j-1 := by
  have less : j-1 < (spine k).length := by rw [spine_length hk]; omega
  have less' : j-1 < ((spine k) ++ Q).length :=
    by rw [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ less',List.getElem_append_left less,← List.getD_eq_getElem _ _ less]
  exact spine_predecessor hk hj jk

theorem spine_chain {k x fuel : ℕ} (Q : Pat) (hk : 3 ≤ k)
    (hx : 1 ≤ x) (xk : x ≤ k) (budget : x-1 ≤ fuel) :
    chainXs (spine k ++ Q) 1 fuel x = (List.range' 1 x).reverse := by
  induction fuel generalizing x with
  | zero =>
    have x1 : x = 1 := by omega
    subst x
    rfl
  | succ fuel ih =>
    by_cases x1 : x = 1
    · subst x
      rfl
    have x2 : 2 ≤ x := by omega
    rw [chainXs,if_pos (show 1 < x by omega),spine_predecessor_append Q hk x2 xk,
      ih (x := x-1) (by omega) (by omega) (by omega)]
    have eq : List.range' 1 x = List.range' 1 (x-1) ++ [x] := by
      have cat := @List.range'_concat 1 1 (x-1)
      have ex : x-1+1 = x := by omega
      have ey : 1+1*(x-1) = x := by omega
      rwa [ex,ey] at cat
    rw [eq,List.reverse_append]
    rfl


def movingSpine (k : ℕ) : Pat := spine k ++ [([2,3,k,k+1,k+2],2)]

def copiedSpineBlock (k : ℕ) : Pat :=
  ((List.range' 3 (k-3)).map spineRow).map (mapRow (sub 2 k (k-2)))

def movingSpineCopy (k : ℕ) : Pat := spine k ++ copiedSpineBlock k

private theorem spine_split {k : ℕ} (hk : 3 ≤ k) :
    spine k = base ++ (List.range' 3 (k-3)).map spineRow ++ [spineRow k] := by
  have eq : k-2 = (k-3)+1 := by omega
  rw [spine,eq,List.range'_concat,List.map_append,List.map_singleton]
  simp only [Nat.one_mul,show 3+(k-3)=k by omega,List.append_assoc]

private theorem spine_row_ap {k j : ℕ} (hk : 4 ≤ k) (hj : 3 ≤ j) (jk : j < k) :
    ap (spineRow j).1 [2,3,k,k+1,k+2] 2 =
      some ((spineRow j).1.map (sub 2 k (k-2))) := by
  apply ap_of_entries (by simp [fromEnd,List.getD])
  intro x hx
  have cap : x ≤ k := by
    by_cases root : j = 3
    · subst j
      simp [spineRow,nodeRow] at hx
      omega
    · simp [spineRow,nodeRow,root,show j-1 ≠ 0 by omega] at hx
      omega
  exact apEntry_T (by decide) (by omega) (by omega) cap (by omega)

theorem movingSpine_copied {k : ℕ} (hk : 4 ≤ k) :
    copied (movingSpine k) = some (movingSpineCopy k) := by
  let B := (List.range' 3 (k-3)).map spineRow
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [2,3,k,k+1,k+2] 2).map (fun s => (s,r.2))) B =
      some (copiedSpineBlock k) := by
    apply optMap_eq_map
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hj
    simp only [Nat.one_mul] at he
    rw [spine_row_ap hk (by omega) (by omega)]
    rfl
  have h := copied_block (pre := base) (blk := B) (mid := [spineRow k])
    (t := [2,3,k,k+1,k+2]) (l := 2) (by simp) rfl
    (by simp [B,fromEnd,List.getD]) (by simp [base,B]) hmap
  simpa only [movingSpine,movingSpineCopy,spine_split (by omega : 3 ≤ k),B] using h

def newSpineRoot (k : ℕ) : Row × ℕ := ([0,1,k,k+1,k+2],2)

private theorem copiedSpineBlock_split {k : ℕ} (hk : 4 ≤ k) :
    copiedSpineBlock k =
      newSpineRoot k ::
        (((List.range' 4 (k-4)).map spineRow).map (mapRow (sub 2 k (k-2)))) := by
  have eq : k-3 = (k-4)+1 := by omega
  rw [copiedSpineBlock,eq,List.range'_succ]
  simp only [List.map_cons]
  simp [spineRow,nodeRow,mapRow,sub,newSpineRoot]
  omega

private theorem spine_suitable {k : ℕ} {r : Row × ℕ}
    (mem : r ∈ spine k) (fit : suitable r.1 = true) : r = ([0,1,2,3,4],2) := by
  rw [spine,List.mem_append] at mem
  rcases mem with hb | hs
  · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl <;> simp [suitable] at fit
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,_,eq⟩ := List.mem_range'.mp hj
    by_cases h : j = 3
    · rw [h]
      rfl
    · have nz : j-1 ≠ 0 := by omega
      simp [spineRow,nodeRow,h,nz,suitable] at fit

theorem spine_stable {k : ℕ} (hk : 4 ≤ k) : Stable (spine k) := by
  intro Q r mem fit
  obtain rfl := spine_suitable mem fit
  change ((chainXs (spine k ++ Q) 1 2 2).drop 1).dropLast = []
  rw [spine_chain Q (by omega) (by decide) (by omega) (by decide)]
  rfl

private theorem copiedSpineBlock_positions {k : ℕ} (hk : 4 ≤ k) :
    newPositions (copiedSpineBlock k) = [0] := by
  rw [copiedSpineBlock_split hk,← List.singleton_append]
  simpa using
    (LogicUnity.CrossRepo.RawSingleCompletion.positions_one [] _ (newSpineRoot k)
      (by simp [LogicUnity.CrossRepo.RawSingleCompletion.ordinary]) (by simp [newSpineRoot,suitable]) (by
        intro r hr
        simp only [List.mem_map] at hr
        obtain ⟨j,hj,rfl⟩ := hr
        obtain ⟨i,_,eq⟩ := List.mem_range'.mp hj
        have h3 : j ≠ 3 := by omega
        have nz : j-1 ≠ 0 := by omega
        simp [mapRow,spineRow,nodeRow,h3,nz,suitable]))

theorem movingSpine_move {k : ℕ} (hk : 4 ≤ k) :
    M (movingSpine k) = some (fullcomp (movingSpineCopy k) (k+1)) := by
  unfold M
  rw [movingSpine_copied hk,Option.map_some]
  unfold movingSpineCopy
  rw [replay_complete_suffix_agrees _ _ (spine_stable hk),replayCompleteSuffix,
    copiedSpineBlock_positions hk,List.foldl_cons,List.foldl_nil,spine_length (by omega),Nat.add_zero]


private theorem copy_root_at {k : ℕ} (hk : 4 ≤ k) :
    (movingSpineCopy k)[k]? = some (newSpineRoot k) := by
  unfold movingSpineCopy
  rw [List.getElem?_append_right (by rw [spine_length (by omega)]),
    spine_length (by omega),Nat.sub_self,copiedSpineBlock_split hk]
  rfl

theorem movingSpine_chain {k : ℕ} (hk : 4 ≤ k) :
    fullcomp (movingSpineCopy k) (k+1) =
      comp (movingSpineCopy k) (k+1) (List.range' 2 (k-2)).reverse := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,copy_root_at hk]
  change comp (movingSpineCopy k) (k+1)
    ((chainXs (spine k ++ copiedSpineBlock k) 1 k k).drop 1).dropLast = _
  rw [spine_chain _ (by omega) (by omega) le_rfl (by omega)]
  have rr : List.range' 1 k = (1 :: List.range' 2 (k-2)) ++ [k] := by
    have h := @List.range'_concat 1 1 (k-1)
    rw [show k-1+1=k by omega, show 1+1*(k-1)=k by omega] at h
    rw [h,show k-1=(k-2)+1 by omega,List.range'_succ]
  simp [rr]

private theorem movingSpine_sort {k : ℕ} :
    (List.range' 2 (k-2)).reverse.insertionSort (· ≤ ·) = List.range' 2 (k-2) := by
  let L := List.range' 2 (k-2)
  exact ((List.perm_insertionSort (· ≤ ·) L.reverse).trans (List.reverse_perm L)).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) (List.pairwise_le_range' _)

private theorem movingSpine_core {k : ℕ} (hk : 4 ≤ k) :
    [0,1] ++ List.range' 2 (k-2) ++ [k,k+1] ++ List.range' (k+2) (k-2+1) =
      List.range (2*k+1) := by
  change List.range' 0 2 ++ List.range' 2 (k-2) ++ List.range' k 2 ++
    List.range' (k+2) (k-2+1) = _
  have a : List.range' 0 2 ++ List.range' 2 (k-2) = List.range' 0 k := by
    simpa only [Nat.one_mul,Nat.zero_add,show 2+(k-2)=k by omega] using
      (@List.range'_append 0 2 (k-2) 1)
  have b : List.range' 0 k ++ List.range' k 2 = List.range' 0 (k+2) := by
    simpa only [Nat.one_mul,Nat.zero_add] using (@List.range'_append 0 k 2 1)
  have c : List.range' 0 (k+2) ++ List.range' (k+2) (k-2+1) = List.range' 0 (2*k+1) := by
    simpa only [Nat.one_mul,Nat.zero_add,show k+2+(k-2+1)=2*k+1 by omega] using
      (@List.range'_append 0 (k+2) (k-2+1) 1)
  rw [a,b,c,← List.range_eq_range']

/-- The literal call produces a **consecutive** row of step k at
position 2k−1 (one-based), not just some tall row of that width. -/
theorem movingSpine_wideRow {k : ℕ} (hk : 4 ≤ k) :
    ∃ Q, M (movingSpine k) = some Q ∧ Q[2*k-2]? = some (List.range (2*k+1),k) := by
  refine ⟨_,movingSpine_move hk,?_⟩
  rw [movingSpine_chain hk]
  unfold comp
  simp only [movingSpine_sort,List.length_range',if_neg (show k-2 ≠ 0 by omega),
    Nat.add_sub_cancel,copy_root_at hk]
  let P := movingSpineCopy k
  have hsize : k ≤ P.length := by
    unfold P movingSpineCopy
    rw [List.length_append,spine_length (by omega)]
    omega
  let C := (List.range (k-2)).map (fun r =>
    ([0,1] ++ (List.range' 2 (k-2)).take (r+1) ++ [k,k+1] ++ List.range' (k+1+1) (r+1),
      2+r+1))
  have len : ((P.take k)++C).length = 2*k-2 := by
    simp only [List.length_append,List.length_take,Nat.min_eq_left hsize,C,List.length_map,List.length_range]
    omega
  change (((P.take k) ++ C) ++
    [([0,1] ++ List.range' 2 (k-2) ++ [k,k+1] ++ List.range' (k+1+1) (k-2+1),2+(k-2))] ++
      _)[2*k-2]? = _
  rw [List.append_assoc,List.getElem?_append_right (by omega),len,Nat.sub_self]
  simp only [List.getElem?_append_left (by simp : 0 < [_].length),List.getElem?_cons_zero]
  rw [show k+1+1=k+2 by omega,movingSpine_core hk,show 2+(k-2)=k by omega]


theorem spine_valid {k : ℕ} (hk : 3 ≤ k) : Valid (spine k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases basecase : k = 2
    · subst k
      exact valid_iff_syntax.mpr (by decide)
    have kl : 3 ≤ k := by omega
    have eq : spine (k+1) = spine k ++ [spineRow (k+1)] := by
      rw [spine_split (by omega : 3 ≤ k+1)]
      simp only [show k+1-3=k-2 by omega,spine]
    rw [eq]
    apply valid_snoc (ih kl)
    rw [spine_length kl]
    have nz : k+1-1 ≠ 0 := by omega
    have h3 : k+1 ≠ 3 := by omega
    simp only [spineRow,nodeRow,if_neg h3,if_neg nz]
    refine ⟨?_,by simp,rfl,rfl,?_⟩
    · simp [Increasing,List.pairwise_cons]
      omega
    · apply Or.inr; apply Or.inr; simp

theorem movingSpine_valid {k : ℕ} (hk : 4 ≤ k) : Valid (movingSpine k) := by
  apply valid_snoc (spine_valid (by omega))
  rw [spine_length (by omega)]
  refine ⟨?_,by simp,rfl,rfl,?_⟩
  · simp [Increasing,List.pairwise_cons]
    omega
  · apply Or.inl; simp

theorem movingSpine_certified {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {k : ℕ} (hk : 4 ≤ k) {X : ℕ → Ω} (C : Cert system (movingSpine k) X) :
    ∃ Q θ, M (movingSpine k) = some Q ∧
      Q[2*k-2]? = some (List.range (2*k+1),k) ∧ Cert system Q θ ∧
      θ (Q.length+1) < X (k+2) := by
  obtain ⟨Q,run,wide⟩ := movingSpine_wideRow hk
  obtain ⟨θ,good,drop⟩ := ReflectionCompletion.cert_M imageSystem (movingSpine_valid hk) run C
  have len : (movingSpine k).length+1 = k+2 := by
    simp [movingSpine,spine_length (by omega : 3 ≤ k),Nat.add_assoc]
  exact ⟨Q,θ,run,wide,good,len ▸ drop⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.movingSpine_wideRow
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.movingSpine_certified
