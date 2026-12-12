import LogicUnity.Lanes.AstraA6.GapSeam

/-! Row splicing for a nonempty raw completion at a translated address. -/
namespace LogicUnity.Lanes.AstraA6.GapCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open GapCopy GapSeam

private def raiseAfter (i u x : ℕ) : ℕ := if i < x then x+u else x

private def splice (s : Row) (l i : ℕ) (T : List ℕ) : Pat :=
  (List.range T.length).map (fun r =>
    (s.take l ++ T.take (r+1) ++ (s.drop l).dropLast ++ List.range' (i+1) (r+1),
      l+r+1)) ++
  [(s.take l ++ T ++ (s.drop l).dropLast ++ List.range' (i+1) (T.length+1),
      l+T.length)]

private def compTail (B : Pat) (i k : ℕ) (T : List ℕ) : Pat :=
  let T := T.insertionSort (· ≤ ·)
  let u := T.length
  if u = 0 then B else
  match B[k]? with
  | none => B
  | some (s,l) =>
    B.take k ++ splice s l i T ++ (B.drop (k+1)).map (mapRow (raiseAfter i u))

private theorem comp_append (P B : Pat) (k : ℕ) (T : List ℕ) :
    comp (P++B) (P.length+k+1) T = P ++ compTail B (P.length+k+1) k T := by
  unfold comp compTail
  simp only [Nat.add_sub_cancel]
  split
  · rfl
  · rw [List.getElem?_append_right (by omega : P.length ≤ P.length+k),Nat.add_sub_cancel_left]
    cases eK : B[k]? with
    | none => rfl
    | some z =>
      obtain ⟨s,l⟩ := z
      simp only
      rw [List.take_append,List.take_of_length_le (by omega : P.length ≤ P.length+k),
          Nat.add_sub_cancel_left,List.drop_append,
          List.drop_eq_nil_of_le (by omega : P.length ≤ P.length+k+1),List.nil_append]
      have e : P.length+k+1-P.length=k+1 := by omega
      rw [←e]
      simp only [splice,List.append_assoc]
      rfl

private theorem sh_mono (h d : ℕ) : StrictMono (sh h d) := by
  intro a b hab
  unfold sh
  split_ifs <;> omega

private theorem raise_commutes {h d i : ℕ} (hi : h ≤ i) (u x : ℕ) :
    raiseAfter (sh h d i) u (sh h d x) = sh h d (raiseAfter i u x) := by
  unfold raiseAfter
  by_cases lt : i < x
  · have hs := sh_mono h d lt
    rw [if_pos hs,if_pos lt]
    unfold sh
    rw [if_neg (by omega : ¬ x < h), if_neg (by omega : ¬ x+u < h)]
    omega
  · have hs : ¬ sh h d i < sh h d x := fun e => lt ((sh_mono h d).lt_iff_lt.mp e)
    rw [if_neg hs,if_neg lt]

private theorem splice_commutes {h d i : ℕ} (hi : h ≤ i) (s : Row) (l : ℕ)
    (T : List ℕ) :
    splice (s.map (sh h d)) l (sh h d i) (T.map (sh h d)) =
      (splice s l i T).map (mapRow (sh h d)) := by
  let f := sh h d
  have e (n : ℕ) : List.range' (f i+1) n = (List.range' (i+1) n).map f := by
    simp only [List.range'_eq_map_range,List.map_map]
    apply List.map_congr_left
    intro x _
    change f i+1+x = f (i+1+x)
    unfold f sh
    rw [if_neg (by omega : ¬ i < h),if_neg (by omega : ¬ i+1+x < h)]
    omega
  change splice (s.map f) l (f i) (T.map f) = (splice s l i T).map (mapRow f)
  simp only [splice,List.length_map,List.map_append,List.map_map,List.map_singleton,
    ← List.map_take,← List.map_drop,← List.map_dropLast,e,mapRow]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_append]

private theorem tail_commutes {h d i : ℕ} (hi : h ≤ i) (B : Pat) (k : ℕ)
    (T : List ℕ) :
    compTail (B.map (mapRow (sh h d))) (sh h d i) k (T.map (sh h d)) =
      (compTail B i k T).map (mapRow (sh h d)) := by
  let f := sh h d
  change compTail (B.map (mapRow f)) (f i) k (T.map f) = _
  have sort :
      (T.map f).insertionSort (· ≤ ·) = (T.insertionSort (· ≤ ·)).map f :=
    (List.map_insertionSort (· ≤ ·) (· ≤ ·) f T
      (fun a _ b _ => (sh_mono h d).le_iff_le.symm)).symm
  unfold compTail
  simp only [sort,List.length_map]
  split
  · rfl
  · rw [List.getElem?_map]
    cases hk : B[k]? with
    | none => rfl
    | some r =>
      obtain ⟨s,l⟩ := r
      have hs (V : List ℕ) : splice (s.map f) l (f i) (V.map f) =
          (splice s l i V).map (mapRow f) := splice_commutes hi s l V
      have hm (u : ℕ) (Q : Pat) :
          (Q.map (mapRow f)).map (mapRow (raiseAfter (f i) u)) =
            (Q.map (mapRow (raiseAfter i u))).map (mapRow f) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply,mapRow,Prod.mk.injEq,and_true,List.map_map]
        apply List.map_congr_left
        intro x _
        exact raise_commutes hi u x
      change (B.map (mapRow f)).take k ++
          splice (s.map f) l (f i) ((T.insertionSort (· ≤ ·)).map f) ++
          ((B.map (mapRow f)).drop (k+1)).map
            (mapRow (raiseAfter (f i) (T.insertionSort (· ≤ ·)).length)) = _
      simp only [← List.map_take,← List.map_drop,hs,hm,List.map_append]
      rfl

/-- The row mutation itself commutes with an earlier inserted band.
This allows all literal internal completion payloads, not just empty ones. -/
theorem comp_internal (U D B : Pat) (k : ℕ) (T : List ℕ) :
    let f := sh (U.length+1) D.length
    let i := U.length+k+1
    comp (frame U D B) (f i) (T.map f) =
      frame U D ((comp (U++B) i T).drop U.length) := by
  let f := sh (U.length+1) D.length
  let i := U.length+k+1
  have hi : U.length+1 ≤ i := by dsimp [i]; omega
  have hei : f i=(U++D).length+k+1 := by
    simp only [f,sh,if_neg (not_lt.mpr hi),i,List.length_append]
    omega
  change comp (frame U D B) (f i) (T.map f) =
    frame U D ((comp (U++B) i T).drop U.length)
  rw [hei]
  unfold frame
  rw [comp_append (U++D),show i=U.length+k+1 from rfl,comp_append U]
  simp only [List.drop_left]
  rw [← hei,tail_commutes hi]


/-- One actual full completion at an old suffix row commutes with the
new band, including its choice of the completion chain and all inserted rows. -/
theorem fullcomp_internal (U D B : Pat) (k : ℕ) (down : Downward (U++B)) :
    let f := sh (U.length+1) D.length
    let i := U.length+k+1
    fullcomp (frame U D B) (f i) =
      frame U D ((fullcomp (U++B) i).drop U.length) := by
  let f := sh (U.length+1) D.length
  let i := U.length+k+1
  have hi : U.length+1 ≤ i := by dsimp [i]; omega
  have hei : f i=(U++D).length+k+1 := by
    simp only [f,sh,if_neg (not_lt.mpr hi),i,List.length_append]
    omega
  have getNew : (frame U D B)[f i-1]? = (B[k]?).map (mapRow f) := by
    rw [hei,frame,Nat.add_sub_cancel,
      List.getElem?_append_right (by omega : (U++D).length ≤ (U++D).length+k)]
    rw [Nat.add_sub_cancel_left,List.getElem?_map]
  have getOld : (U++B)[i-1]? = B[k]? := by
    rw [show i-1=U.length+k by simp [i],
      List.getElem?_append_right (by omega : U.length ≤ U.length+k),Nat.add_sub_cancel_left]
  have hget (s : Row) (n : ℕ) : (s.map f).getD n 0 = f (s.getD n 0) := by
    have hz : f 0 = 0 := by simp [f,sh]
    conv_lhs => rw [←hz]
    rw [List.getD_map]
  change fullcomp (frame U D B) (f i) = _
  unfold fullcomp
  rw [getNew,getOld]
  cases e : B[k]? with
  | none => simp
  | some r =>
    obtain ⟨s,l⟩ := r
    change comp (frame U D B) (f i)
      (((chainXs (frame U D B) ((s.map f).getD (l-1) 0) ((s.map f).getD l 0)
        ((s.map f).getD l 0)).drop 1).dropLast) = _
    rw [hget,hget,completion_payload_frame U D B down]
    exact comp_internal U D B k _

/-- Completing an internal row retains the literal unshifted prefix. -/
theorem fullcomp_retains (U B : Pat) (k : ℕ) :
    U <+: fullcomp (U++B) (U.length+k+1) := by
  unfold fullcomp
  simp only [Nat.add_sub_cancel]
  split
  · exact List.prefix_append ..
  · rw [comp_append U]
    exact List.prefix_append ..


/-- Descent law checked at each original completion, not at the newly
inserted rows or at unrelated extensions. -/
def GoodSteps (U : Pat) : Pat → List ℕ → Prop
  | _, [] => True
  | q, k::ks => Downward q ∧ GoodSteps U (fullcomp q (U.length+k+1)) ks

def suffixFold (U P : Pat) (ks : List ℕ) : Pat :=
  ks.foldl (fun q k => fullcomp q (U.length+k+1)) P

theorem suffixFold_retains (U B : Pat) (ks : List ℕ) :
    U <+: suffixFold U (U++B) ks := by
  induction ks generalizing B with
  | nil => exact List.prefix_append ..
  | cons k ks ih =>
    obtain ⟨C,e⟩ := fullcomp_retains U B k
    change U <+: suffixFold U (fullcomp (U++B) (U.length+k+1)) ks
    rw [←e]
    exact ih C

theorem suffixFold_frame (U D B : Pat) (ks : List ℕ) (good : GoodSteps U (U++B) ks) :
    suffixFold (U++D) (frame U D B) ks =
      frame U D ((suffixFold U (U++B) ks).drop U.length) := by
  induction ks generalizing B with
  | nil => simp [suffixFold]
  | cons k ks ih =>
    have down := good.1
    have next := good.2
    obtain ⟨C,e⟩ := fullcomp_retains U B k
    have hf := fullcomp_internal U D B k down
    have hv : sh (U.length+1) D.length (U.length+k+1) = (U++D).length+k+1 := by
      simp only [sh,if_neg (by omega : ¬ U.length+k+1 < U.length+1),List.length_append]
      omega
    dsimp only at hf
    rw [hv,←e,List.drop_left] at hf
    change suffixFold (U++D) (fullcomp (frame U D B) ((U++D).length+k+1)) ks =
      frame U D ((suffixFold U (fullcomp (U++B) (U.length+k+1)) ks).drop U.length)
    rw [hf,←e]
    rw [←e] at next
    exact ih C next


theorem newPositions_map_frame (B : Pat) (f : ℕ → ℕ) :
    newPositions (B.map (mapRow f)) = newPositions B := by
  unfold newPositions
  simp only [List.length_map]
  apply List.filter_congr
  intro k _
  have z : mapRow f ([],0) = ([],0) := rfl
  conv_lhs => rw [←z, List.getD_map]
  simp [mapRow,suitable]

theorem complete_suffix_frame (U D B : Pat) (good : GoodSteps U (U++B) (newPositions B)) :
    let f := sh (U.length+1) D.length
    replayCompleteSuffix (U++D) (B.map (mapRow f)) =
      frame U D ((replayCompleteSuffix U B).drop U.length) := by
  let f := sh (U.length+1) D.length
  change suffixFold (U++D) (frame U D B) (newPositions (B.map (mapRow f))) =
    frame U D ((suffixFold U (U++B) (newPositions B)).drop U.length)
  rw [newPositions_map_frame]
  exact suffixFold_frame U D B _ good

/-- The original M operation commutes across any earlier band for an
internal copy window and its complete nonempty completion schedule.
The two old prefixes need only their usual stability certificates. -/
theorem M_internal {U D B C : Pat} {t : Row} {l : ℕ}
    (Ulen : 2 ≤ U.length)
    (len : l+2 ≤ t.length)
    (inside : U.length+1 ≤ fromEnd t (l+2))
    (ord : fromEnd t (l+2) ≤ fromEnd t (l+1))
    (hi : fromEnd t (l+1) ≤ fromEnd t 2)
    (endIn : fromEnd t (l+1) ≤ (U++B).length+1)
    (cp : copied ((U++B)++[(t,l)]) = some (U++C))
    (old : Stable U) (inserted : Stable (U++D))
    (good : GoodSteps U (U++C) (newPositions C)) :
    let f := sh (U.length+1) D.length
    M (frame U D B ++ [(t.map f,l)]) =
      (M ((U++B)++[(t,l)])).map
        (fun q => frame U D (q.drop U.length)) := by
  let f := sh (U.length+1) D.length
  have cpNew : copied (frame U D B ++ [(t.map f,l)]) = some (frame U D C) := by
    have e := copied_internal (D:=D) Ulen len inside ord hi endIn
    dsimp only at e
    rw [cp] at e
    simpa only [Option.map_some,List.drop_left] using e
  change M (frame U D B ++ [(t.map f,l)]) = _
  rw [M,M,cp,cpNew]
  simp only [Option.map_some,Option.some.injEq]
  rw [replay_complete_suffix_agrees U C old]
  change (((List.range ((U++D)++C.map (mapRow f)).length).reverse.filter
      (fun k => suitable (((U++D)++C.map (mapRow f)).getD k ([],0)).1)).foldl
      (fun q k => fullcomp q (k+1)) ((U++D)++C.map (mapRow f))) = _
  rw [replay_complete_suffix_agrees (U++D) _ inserted]
  exact complete_suffix_frame U D C good


/-- The wide step is not just an empty-payload boundary case: the
copied row inserts two rows, then the old selected row inserts two more. -/
theorem nonempty_M_control :
    let B : Pat := [nodeRow 0 3,nodeRow 3 4,nodeRow 4 5,nodeRow 5 6,
      ([0,1,2,5,6,7,8],3)]
    let D : Pat := [nodeRow 0 3,nodeRow 0 4]
    let t : Row := [7,8,9]
    let f := sh 3 2
    (((chainXs (base++B) 2 5 5).drop 1).dropLast = [4,3]) ∧
    (M ((base++B)++[(t,1)])).map List.length = some 12 ∧
    (M (frame base D B ++ [(t.map f,1)])).map List.length = some 14 ∧
    M (frame base D B ++ [(t.map f,1)]) =
      (M ((base++B)++[(t,1)])).map (fun q => frame base D (q.drop base.length)) := by decide

end LogicUnity.Lanes.AstraA6.GapCompletion
