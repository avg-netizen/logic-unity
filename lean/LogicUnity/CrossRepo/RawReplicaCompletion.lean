import LogicUnity.CrossRepo.RawExpansionCompletion
import LogicUnity.CrossRepo.RawNormalizationReduction
import LogicUnity.CrossRepo.WideCompletionRibbon

/-! Full completion of one copied window is exactly the
affine copy of completion on the original window. -/
namespace LogicUnity.CrossRepo.RawReplicaCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionLocality
open LogicUnity.CrossRepo.RawNormalizationReduction RawCompletionTransport
open LogicUnity.CrossRepo.RawStableCopy

theorem sort_map (f : ℕ→ℕ) (inc : StrictMono f) (S : Row) :
    (S.insertionSort (·≤·)).map f=(S.map f).insertionSort (·≤·) := by
  have ordered (x : ℕ) (L : Row) :
      (L.orderedInsert (·≤·) x).map f=(L.map f).orderedInsert (·≤·) (f x) := by
    induction L with
    | nil => rfl
    | cons y ys ih =>
      by_cases xy : x≤y
      · simp [List.orderedInsert,xy,inc.monotone xy]
      · have no : ¬f x≤f y := not_le.mpr (inc (not_le.mp xy))
        simp [List.orderedInsert,xy,no,ih]
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.insertionSort_cons,List.map_cons,ordered,ih]

theorem mapped_getD (L : Row) (f : ℕ→ℕ) (zero : f 0=0) (k : ℕ) :
    (L.map f).getD k 0=f (L.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases L[k]? <;> simp [zero]

theorem map_core (f : ℕ→ℕ) (r : Row×ℕ) (S : Row) :
    (completedCore r S).map f=completedCore (mapRow f r) (S.map f) := by
  simp only [completedCore,mapRow,List.map_append,List.map_take,List.map_dropLast,List.map_drop]

theorem copy_block {a i d : ℕ} (cut : a ≤ i) (r : Row×ℕ) (S : Row) :
    let f := sh a d
    (compBlock r i S).map (mapRow f)=compBlock (mapRow f r) (i+d) (S.map f) := by
  intro f
  have ranges (k : ℕ) :
      (List.range' (i+1) k).map f=List.range' (i+d+1) k := by
    apply LogicUnity.CrossRepo.WideCompletionRibbon.ranges_map
    intro j _
    simp only [f,sh,if_neg (show ¬ (i+1+j < a) by omega)]
    omega
  simp only [compBlock,List.map_append,List.map_map,List.length_map,List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,mapRow,List.map_append,map_core,List.map_take,ranges]
  · simp only [mapRow,List.map_append,map_core,ranges]

theorem later_commute {a i d h : ℕ} (cut : a ≤ i+1) (x : ℕ) :
    sh (i+1+d) h (sh a d x)=sh a d (sh (i+1) h x) := by
  by_cases low : x<a
  · simp only [sh,if_pos low,if_pos (show x < i+1 by omega),
      if_pos (show x < i+1+d by omega)]
  · unfold sh
    rw [if_neg low]
    by_cases early : x < i+1
    · rw [if_pos (show x+d < i+1+d by omega),if_pos early,if_neg low]
    · rw [if_neg (show ¬ (x+d < i+1+d) by omega),if_neg early,if_neg (show ¬ (x+h < a) by omega)]
      omega

theorem later_map_commute {a i d h : ℕ} (cut : a ≤ i+1) :
    laterRow (i+d) h ∘ mapRow (sh a d)=mapRow (sh a d) ∘ laterRow i h := by
  have eb : bump i h=sh (i+1) h := by
    funext x; unfold bump sh; split <;> split <;> omega
  have ea : bump (i+d) h=sh (i+1+d) h := by
    funext x; unfold bump sh; split <;> split <;> omega
  funext r
  simp only [Function.comp_apply,laterRow,mapRow,eb,ea,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  exact later_commute cut x

theorem replica_source {U B X : Pat} {j : ℕ} (fit : j < B.length) :
    let f := sh (U.length+1) (X.length-U.length)
    (X++B.map (mapRow f))[X.length+j]'(by simp; omega)=mapRow f B[j] := by
  intro f
  simp only [List.getElem_append_right (by omega : X.length ≤ X.length+j),List.getElem_map,Nat.add_sub_cancel_left]

theorem affine_completion {U B X : Pat} (length_le : U.length≤X.length)
    {j : ℕ} (fit : j < B.length)
    (transport :
      let f := sh (U.length+1) (X.length-U.length)
      let r := B[j]
      (inserted (U++B) (gapLo r) (gapHi r)).map f=
        inserted (X++B.map (mapRow f)) (gapLo (mapRow f r)) (gapHi (mapRow f r))) :
    let d := X.length-U.length
    let f := sh (U.length+1) d
    let B' := (fullcomp (U++B) (U.length+j+1)).drop U.length
    fullcomp (X++B.map (mapRow f)) (X.length+j+1)=X++B'.map (mapRow f) := by
  intro d f B'
  let i := U.length+j
  let k := X.length+j
  let P := U++B
  let Q := X++B.map (mapRow f)
  let r := B[j]
  have ix : i < P.length := by simp [P,i]; omega
  have kx : k < Q.length := by simp [Q,k]; omega
  have orig : P[i]=r := by
    simp only [P,i,List.getElem_append_right (by omega : U.length ≤ U.length+j),Nat.add_sub_cancel_left,r]
  have copy : Q[k]=mapRow f r := replica_source fit
  have t : i+d=k := by dsimp [i,d,k]; omega
  have d0 : f 0=0 := by simp [f,sh]
  let T := inserted P (gapLo r) (gapHi r)
  let T' := inserted Q (gapLo (mapRow f r)) (gapHi (mapRow f r))
  have e : T.map f=T' := transport
  have cp : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem ix,orig]
    simp only [T,inserted,gapLo,gapHi]
  have cq : fullcomp Q (k+1)=comp Q (k+1) T' := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem kx,copy]
    rfl
  change fullcomp Q (k+1)=X++((fullcomp P (i+1)).drop U.length).map (mapRow f)
  rw [cp,cq,←e]
  by_cases z : T=[]
  · simp [z,comp,P,Q]
  · have z' : T.map f≠[] := by simp [z]
    rw [splice_relation i (List.getElem?_eq_getElem ix |>.trans (congrArg some orig)) z,
      splice_relation k (List.getElem?_eq_getElem kx |>.trans (congrArg some copy)) z',
      ←sort_map f (shift_mono ..)]
    let S := T.insertionSort (·≤·)
    change splice Q k (mapRow f r) (S.map f)=X++((splice P i r S).drop U.length).map (mapRow f)
    have cut : U.length+1≤ i+1 := by dsimp [i]; omega
    have preP : P.take i=U++B.take j := by simp [P,i,List.take_append]
    have preQ : Q.take k=X++(B.take j).map (mapRow f) := by
      simp [Q,k,List.take_append,List.map_take]
    have postP : P.drop (i+1)=B.drop (j+1) := by
      simp [P,i,List.drop_append,Nat.add_assoc]
    have postQ : Q.drop (k+1)=(B.drop (j+1)).map (mapRow f) := by
      simp [Q,k,List.drop_append,List.map_drop,Nat.add_assoc]
    have mid := copy_block (d:=d) cut r S
    have ixk : i+1+d=k+1 := by omega
    rw [ixk] at mid
    have tail : ((P.drop (i+1)).map (laterRow (i+1) S.length)).map (mapRow f)=
        (Q.drop (k+1)).map (laterRow (k+1) (S.map f).length) := by
      rw [postP,postQ,List.length_map,List.map_map,List.map_map,←t]
      exact congrArg (fun g => (B.drop (j+1)).map g)
        (by simpa only [Nat.add_assoc,Nat.add_comm 1 d] using (later_map_commute
          (a:=U.length+1) (i:=i+1) (d:=d) (h:=S.length) (by omega)).symm)
    unfold splice
    rw [preP,preQ,←mid,←tail,show U++B.take j++compBlock r (i+1) S++
      List.map (laterRow (i+1) S.length) (P.drop (i+1))=
      U++(B.take j++compBlock r (i+1) S++List.map (laterRow (i+1) S.length) (P.drop (i+1)))
      by simp only [List.append_assoc],List.drop_left]
    simp only [List.map_append,List.append_assoc]
    rfl

theorem replica_step {U B X : Pat} (v : Valid (U++B)) (keep : U <+: X)
    {j : ℕ} (fit : j < B.length) (awake : suitable B[j].1=true) :
    let d := X.length-U.length
    let f := sh (U.length+1) d
    let B' := (fullcomp (U++B) (U.length+j+1)).drop U.length
    fullcomp (X++B.map (mapRow f)) (X.length+j+1)=X++B'.map (mapRow f) := by
  apply affine_completion keep.length_le fit
  intro f r
  have inP : U.length+j<(U++B).length := by simp; omega
  have orig : (U++B)[U.length+j]=r := by
    simp only [List.getElem_append_right (by omega : U.length≤U.length+j),Nat.add_sub_cancel_left,r]
  have g := (gap_bounds (v.rows _ inP) (by rwa [orig])).2.1
  rw [orig] at g
  have h : gapHi r≤(U++B).length := by omega
  have z := copied_insertions v keep (l:=gapLo r) h
  have f0 : f 0=0 := by simp [f,sh]
  simpa only [gapLo,gapHi,mapRow,mapped_getD _ _ f0] using z

end LogicUnity.CrossRepo.RawReplicaCompletion
